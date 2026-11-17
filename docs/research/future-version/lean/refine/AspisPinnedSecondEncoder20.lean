import AspisPinnedSecondEncoder19
import AspisPinnedNaturalEvalCells
import AspisPinnedScalarHornerCells
import R1NaturalEmbedding
import AspisPinnedFinalCoordinates
import AspisPinnedSecondValue20
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 AspisCircleTensorBinding AspisCircleGroupOrder
open AspisRefine.Pinned
attribute [local irreducible] naturalEval FinalMessageValues word
theorem CirclePower1506877440 : (g^(1506877440:Nat)).val = (1486349469,560739205) := by
  exact circle_power_even 753438720 875224046 1597194482 1486349469 560739205 CirclePower753438720 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1785013082634638208) 1486349469 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2795806033569828344) 560739205 2147483647).mpr (by norm_num))
theorem SecondEncoder20X : AspisV5FriReleasedLineGeometry.storedLine16X ⟨17869,by omega⟩ = (1486349469:ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine16X AspisV5FriReleasedLineGeometry.storedLine16Point AspisV5FriReleasedLineGeometry.line16Point
  change AspisCircleGroupOrder.X (g^(1506877440:Int)) = _
  exact circle_nat_coordinate 1506877440 1486349469 560739205 CirclePower1506877440
theorem SecondEncoder20Double0 : doubledFactor ((word 1486349469 0 0 0 0 0 0 0)) 1 = (word 1432300991 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1486349469 : ZMod AspisCircleGroupOrder.P) 1 = 1432300991 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4418469487993163921) 1432300991 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1486349469:ZMod AspisCircleGroupOrder.P) = (word 1486349469 0 0 0 0 0 0 0) from embedded_scalar_word 1486349469,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1432300991:ZMod AspisCircleGroupOrder.P) = (word 1432300991 0 0 0 0 0 0 0) from embedded_scalar_word 1432300991] at hm
  exact hm
theorem SecondEncoder20Double1 : doubledFactor ((word 1432300991 0 0 0 0 0 0 0)) 1 = (word 364824593 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1432300991 : ZMod AspisCircleGroupOrder.P) 1 = 364824593 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4102972257639164161) 364824593 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1432300991:ZMod AspisCircleGroupOrder.P) = (word 1432300991 0 0 0 0 0 0 0) from embedded_scalar_word 1432300991,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (364824593:ZMod AspisCircleGroupOrder.P) = (word 364824593 0 0 0 0 0 0 0) from embedded_scalar_word 364824593] at hm
  exact hm
theorem SecondEncoder20Double2 : doubledFactor ((word 364824593 0 0 0 0 0 0 0)) 1 = (word 1183878722 0 0 0 0 0 0 0) := by
  have h : doubledFactor (364824593 : ZMod AspisCircleGroupOrder.P) 1 = 1183878722 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (266193967315231297) 1183878722 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (364824593:ZMod AspisCircleGroupOrder.P) = (word 364824593 0 0 0 0 0 0 0) from embedded_scalar_word 364824593,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1183878722:ZMod AspisCircleGroupOrder.P) = (word 1183878722 0 0 0 0 0 0 0) from embedded_scalar_word 1183878722] at hm
  exact hm
theorem SecondEncoder20Double3 : doubledFactor ((word 1183878722 0 0 0 0 0 0 0)) 1 = (word 812126137 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1183878722 : ZMod AspisCircleGroupOrder.P) 1 = 812126137 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2803137656808706567) 812126137 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1183878722:ZMod AspisCircleGroupOrder.P) = (word 1183878722 0 0 0 0 0 0 0) from embedded_scalar_word 1183878722,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (812126137:ZMod AspisCircleGroupOrder.P) = (word 812126137 0 0 0 0 0 0 0) from embedded_scalar_word 812126137] at hm
  exact hm
theorem SecondEncoder20Double4 : doubledFactor ((word 812126137 0 0 0 0 0 0 0)) 1 = (word 1932208169 0 0 0 0 0 0 0) := by
  have h : doubledFactor (812126137 : ZMod AspisCircleGroupOrder.P) 1 = 1932208169 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1319097724797085537) 1932208169 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (812126137:ZMod AspisCircleGroupOrder.P) = (word 812126137 0 0 0 0 0 0 0) from embedded_scalar_word 812126137,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1932208169:ZMod AspisCircleGroupOrder.P) = (word 1932208169 0 0 0 0 0 0 0) from embedded_scalar_word 1932208169] at hm
  exact hm
theorem SecondEncoder20Double5 : doubledFactor ((word 1932208169 0 0 0 0 0 0 0)) 1 = (word 56943248 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1932208169 : ZMod AspisCircleGroupOrder.P) 1 = 56943248 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7466856816700665121) 56943248 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1932208169:ZMod AspisCircleGroupOrder.P) = (word 1932208169 0 0 0 0 0 0 0) from embedded_scalar_word 1932208169,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (56943248:ZMod AspisCircleGroupOrder.P) = (word 56943248 0 0 0 0 0 0 0) from embedded_scalar_word 56943248] at hm
  exact hm
theorem SecondEncoder20Twice0 : doubledFactor (word 1486349469 0 0 0 0 0 0 0) 2 = (word 364824593 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder20Double0,SecondEncoder20Double1]
theorem SecondEncoder20Twice2 : doubledFactor (word 364824593 0 0 0 0 0 0 0) 2 = (word 812126137 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder20Double2,SecondEncoder20Double3]
theorem SecondEncoder20Twice4 : doubledFactor (word 812126137 0 0 0 0 0 0 0) 2 = (word 56943248 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder20Double4,SecondEncoder20Double5]
theorem SecondEncoder20N2_0Even : (word 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200) + (word 812126137 0 0 0 0 0 0 0) * (word 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909) = (word 1753764469 813747416 1298905846 1365986558 433059446 1112873658 1312411978 1715183600) := by
  exact scalar_horner_cells 812126137 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909 1753764469 813747416 1298905846 1365986558 433059446 1112873658 1312411978 1715183600
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (610389034758782790) 1753764469 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (656255378245931844) 813747416 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1287111427688120554) 1298905846 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (29082616483063814) 1365986558 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1105705990589739771) 433059446 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (863390389730433218) 1112873658 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (175408248010798988) 1312411978 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1495202110314877733) 1715183600 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_0Odd : (word 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927) + (word 812126137 0 0 0 0 0 0 0) * (word 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409) = (word 1887787684 1362193982 10219186 570662004 628555020 1323165600 509117888 1668572109) := by
  exact scalar_horner_cells 812126137 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409 1887787684 1362193982 10219186 570662004 628555020 1323165600 509117888 1668572109
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1058099268887714633) 1887787684 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (759120882720279911) 1362193982 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (567550696364916222) 10219186 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (931197687853419962) 570662004 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (485094080922005518) 628555020 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1445388471509175632) 1323165600 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1398543784257996141) 509117888 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (895188294463893960) 1668572109 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_0Join : (word 1753764469 813747416 1298905846 1365986558 433059446 1112873658 1312411978 1715183600) + (word 1932208169 0 0 0 0 0 0 0) * (word 1887787684 1362193982 10219186 570662004 628555020 1323165600 509117888 1668572109) = (word 248985156 303885799 1378030207 1451766277 941745781 518400191 1373306999 929217982) := by
  exact scalar_horner_cells 1932208169 1753764469 813747416 1298905846 1365986558 433059446 1112873658 1312411978 1715183600 1887787684 1362193982 10219186 570662004 628555020 1323165600 509117888 1668572109 248985156 303885799 1378030207 1451766277 941745781 518400191 1373306999 929217982
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3647598786116155065) 248985156 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2632042340596786374) 303885799 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (19745595968636280) 1378030207 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1102637787232697234) 1451766277 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1214499144743017826) 941745781 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2556631382372660058) 518400191 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (983721743490039050) 1373306999 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3224028661290542021) 929217982 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_0 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) (word 812126137 0 0 0 0 0 0 0) = (word 248985156 303885799 1378030207 1451766277 941745781 518400191 1373306999 929217982) := by
  rw [natural_eval_four (n := 1),SecondEncoder20Double4,SecondEncoder20Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1932208169 0 0 0 0 0 0 0)*b) SecondEncoder20N2_0Even SecondEncoder20N2_0Odd) SecondEncoder20N2_0Join
theorem SecondEncoder20N2_4Even : (word 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626) + (word 812126137 0 0 0 0 0 0 0) * (word 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860) = (word 100947373 814461346 216081840 171929641 1844502177 1885137253 1746525219 1564494749) := by
  exact scalar_horner_cells 812126137 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860 100947373 814461346 216081840 171929641 1844502177 1885137253 1746525219 1564494749
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1159090859616534447) 100947373 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1338971258903182106) 814461346 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1987000262657883) 216081840 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1232004769238582410) 171929641 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1624698537601708341) 1844502177 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (510363217310158877) 1885137253 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (756924728888235540) 1746525219 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (168994403951543446) 1564494749 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_4Odd : (word 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811) + (word 812126137 0 0 0 0 0 0 0) * (word 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635) = (word 1122522567 593834795 1050810998 655055454 1284132442 2009971045 1227654525 1069768184) := by
  exact scalar_horner_cells 812126137 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635 1122522567 593834795 1050810998 655055454 1284132442 2009971045 1227654525 1069768184
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1022327316606894905) 1122522567 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1575491596427372710) 593834795 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1502723898757389213) 1050810998 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1085005811822750795) 655055454 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (59546336233731123) 1284132442 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1456723908792095755) 2009971045 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (649078428182022837) 1227654525 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (406564667431488806) 1069768184 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_4Join : (word 100947373 814461346 216081840 171929641 1844502177 1885137253 1746525219 1564494749) + (word 1932208169 0 0 0 0 0 0 0) * (word 1122522567 593834795 1050810998 655055454 1284132442 2009971045 1227654525 1069768184) = (word 339834536 886142616 354849912 471529080 676432875 873044951 1777103105 71310950) := by
  exact scalar_horner_cells 1932208169 100947373 814461346 216081840 171929641 1844502177 1885137253 1746525219 1564494749 1122522567 593834795 1050810998 655055454 1284132442 2009971045 1227654525 1069768184 339834536 886142616 354849912 471529080 676432875 873044951 1777103105 71310950
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2168947273945197196) 339834536 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1147412442749901701) 886142616 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2030385594626724502) 354849912 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1265703499538733367) 471529080 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2481211196354820875) 676432875 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3883682474487603858) 873044951 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2372084103661339944) 1777103105 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2067014825625589845) 71310950 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_4 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) (word 812126137 0 0 0 0 0 0 0) = (word 339834536 886142616 354849912 471529080 676432875 873044951 1777103105 71310950) := by
  rw [natural_eval_four (n := 1),SecondEncoder20Double4,SecondEncoder20Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1932208169 0 0 0 0 0 0 0)*b) SecondEncoder20N2_4Even SecondEncoder20N2_4Odd) SecondEncoder20N2_4Join
theorem SecondEncoder20N2_8Even : (word 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522) + (word 812126137 0 0 0 0 0 0 0) * (word 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864) = (word 679472473 345180367 1194414243 1226462410 382389747 1476042976 952327536 1970536038) := by
  exact scalar_horner_cells 812126137 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864 679472473 345180367 1194414243 1226462410 382389747 1476042976 952327536 1970536038
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1650257352079844534) 679472473 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (963591486305488411) 345180367 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (299462811902378229) 1194414243 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (282607814084544556) 1226462410 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1021939817475046464) 382389747 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (916979291873810755) 1476042976 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (97023617066465410) 952327536 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (866274538435427890) 1970536038 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_8Odd : (word 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772) + (word 812126137 0 0 0 0 0 0 0) * (word 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549) = (word 812514460 1409948444 1873865 1631534483 36897687 753486185 43025306 1305704360) := by
  exact scalar_horner_cells 812126137 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549 812514460 1409948444 1873865 1631534483 36897687 753486185 43025306 1305704360
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (609817822494783604) 812514460 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1670390739997901838) 1409948444 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (952334846983526602) 1873865 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (208087514156150936) 1631534483 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1207253869020640664) 36897687 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (913505661190303819) 753486185 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (89399759300020835) 43025306 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (239535427565745985) 1305704360 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_8Join : (word 679472473 345180367 1194414243 1226462410 382389747 1476042976 952327536 1970536038) + (word 1932208169 0 0 0 0 0 0 0) * (word 812514460 1409948444 1873865 1631534483 36897687 753486185 43025306 1305704360) = (word 1197270894 197077610 223986135 1980417129 1524468783 618366748 27604145 1312990021) := by
  exact scalar_horner_cells 1932208169 679472473 345180367 1194414243 1226462410 382389747 1476042976 952327536 1970536038 812514460 1409948444 1873865 1631534483 36897687 753486185 43025306 1305704360 1197270894 197077610 223986135 1980417129 1524468783 618366748 27604145 1312990021
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1569947077722096213) 1197270894 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2724313901710819403) 197077610 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3620698455017428) 223986135 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3152464257284254037) 1980417129 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (71294012620994850) 1524468783 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1455892163361688241) 618366748 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (83133848679252250) 27604145 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2522892632661452878) 1312990021 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_8 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) (word 812126137 0 0 0 0 0 0 0) = (word 1197270894 197077610 223986135 1980417129 1524468783 618366748 27604145 1312990021) := by
  rw [natural_eval_four (n := 1),SecondEncoder20Double4,SecondEncoder20Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1932208169 0 0 0 0 0 0 0)*b) SecondEncoder20N2_8Even SecondEncoder20N2_8Odd) SecondEncoder20N2_8Join
theorem SecondEncoder20N2_12Even : (word 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325) + (word 812126137 0 0 0 0 0 0 0) * (word 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738) = (word 2132927600 303395247 34551026 1078029328 744604623 1081103091 81412038 372437382) := by
  exact scalar_horner_cells 812126137 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738 2132927600 303395247 34551026 1078029328 744604623 1081103091 81412038 372437382
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (626058673554291289) 2132927600 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (640850517610458466) 303395247 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (969953464281155039) 34551026 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (108022444316549218) 1078029328 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1331335346002988780) 744604623 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (145797160559206262) 1081103091 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1534325829050578265) 81412038 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1446227516041650431) 372437382 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_12Odd : (word 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223) + (word 812126137 0 0 0 0 0 0 0) * (word 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288) = (word 596358892 1511550946 1805257694 1696967713 713347332 280112944 1488011534 1655652507) := by
  exact scalar_horner_cells 812126137 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288 596358892 1511550946 1805257694 1696967713 713347332 280112944 1488011534 1655652507
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (851291150666624343) 596358892 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (460404584722010323) 1511550946 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (342722779660344004) 1805257694 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (696517555741826580) 1696967713 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (328531648283309422) 713347332 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1320255203945821430) 280112944 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1121313559193704339) 1488011534 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1570884452644909679) 1655652507 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_12Join : (word 2132927600 303395247 34551026 1078029328 744604623 1081103091 81412038 372437382) + (word 1932208169 0 0 0 0 0 0 0) * (word 596358892 1511550946 1805257694 1696967713 713347332 280112944 1488011534 1655652507) = (word 1656132267 1937834464 1756395948 1841043555 1245546290 1349458209 1921974998 439368763) := by
  exact scalar_horner_cells 1932208169 2132927600 303395247 34551026 1078029328 744604623 1081103091 81412038 372437382 596358892 1511550946 1805257694 1696967713 713347332 280112944 1488011534 1655652507 1656132267 1937834464 1756395948 1841043555 1245546290 1349458209 1921974998 439368763
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1152289524911116348) 1656132267 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2920631086024273121) 1937834464 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3488133663531453312) 1756395948 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3278894878665876825) 1841043555 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1378335542969359731) 1245546290 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (541236519720542627) 1349458209 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2875148041642433284) 1921974998 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3199065299423167065) 439368763 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_12 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) (word 812126137 0 0 0 0 0 0 0) = (word 1656132267 1937834464 1756395948 1841043555 1245546290 1349458209 1921974998 439368763) := by
  rw [natural_eval_four (n := 1),SecondEncoder20Double4,SecondEncoder20Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1932208169 0 0 0 0 0 0 0)*b) SecondEncoder20N2_12Even SecondEncoder20N2_12Odd) SecondEncoder20N2_12Join
theorem SecondEncoder20N1_0Even : (word 248985156 303885799 1378030207 1451766277 941745781 518400191 1373306999 929217982) + (word 364824593 0 0 0 0 0 0 0) * (word 339834536 886142616 354849912 471529080 676432875 873044951 1777103105 71310950) = (word 1745110456 1047897326 1784187174 246849633 1092567573 1790090544 412349594 97602899) := by
  exact scalar_horner_cells 364824593 248985156 303885799 1378030207 1451766277 941745781 518400191 1373306999 929217982 339834536 886142616 354849912 471529080 676432875 873044951 1777103105 71310950 1745110456 1047897326 1784187174 246849633 1092567573 1790090544 412349594 97602899
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (123979996532529004) 1745110456 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (323286619526041087) 1047897326 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (129457976099516023) 1784187174 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (172025406150430717) 246849633 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (246779349255440656) 1092567573 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (318508269437680134) 1790090544 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (648330918373968264) 412349594 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (26015989239411332) 97602899 2147483647).mpr (by norm_num))
theorem SecondEncoder20N1_0Odd : (word 1197270894 197077610 223986135 1980417129 1524468783 618366748 27604145 1312990021) + (word 364824593 0 0 0 0 0 0 0) * (word 1656132267 1937834464 1756395948 1841043555 1245546290 1349458209 1921974998 439368763) = (word 1791054373 1487314080 1536242639 2108958133 1481332238 822482702 329632437 1237429658) := by
  exact scalar_horner_cells 364824593 1197270894 197077610 223986135 1980417129 1524468783 618366748 27604145 1312990021 1656132267 1937834464 1756395948 1841043555 1245546290 1349458209 1921974998 439368763 1791054373 1487314080 1536242639 2108958133 1481332238 822482702 329632437 1237429658
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (604197781459713225) 1791054373 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (706969669827250762) 1487314080 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (640776437099935299) 1536242639 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (671657967628565244) 2108958133 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (454405919836378753) 1481332238 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (492315542487300685) 822482702 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (701183746429129959) 329632437 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (160292531451378480) 1237429658 2147483647).mpr (by norm_num))
theorem SecondEncoder20N1_0Join : (word 1745110456 1047897326 1784187174 246849633 1092567573 1790090544 412349594 97602899) + (word 1183878722 0 0 0 0 0 0 0) * (word 1791054373 1487314080 1536242639 2108958133 1481332238 822482702 329632437 1237429658) = (word 924205649 254411213 24086521 1563376137 986980259 1442120894 778532985 1666494931) := by
  exact scalar_horner_cells 1183878722 1745110456 1047897326 1784187174 246849633 1092567573 1790090544 412349594 97602899 1791054373 1487314080 1536242639 2108958133 1481332238 822482702 329632437 1237429658 924205649 254411213 24086521 1563376137 986980259 1442120894 778532985 1666494931
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2120391163884861762) 924205649 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1760799493290903086) 254411213 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1818724973925414532) 24086521 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2496750659494395659) 1563376137 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1753717717873407409) 986980259 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (973719771900957388) 1442120894 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (390244828657655108) 778532985 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1464966642175539975) 1666494931 2147483647).mpr (by norm_num))
theorem SecondEncoder20N1_0 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) (word 364824593 0 0 0 0 0 0 0) = (word 924205649 254411213 24086521 1563376137 986980259 1442120894 778532985 1666494931) := by
  rw [natural_eval_four (n := 4),SecondEncoder20Double2,SecondEncoder20Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+0) = 0+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder20N2_0]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+1) = 4+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder20N2_4]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+2) = 8+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder20N2_8]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+3) = 12+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder20N2_12]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1183878722 0 0 0 0 0 0 0)*b) SecondEncoder20N1_0Even SecondEncoder20N1_0Odd) SecondEncoder20N1_0Join
theorem SecondEncoder20N2_1Even : (word 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410) + (word 812126137 0 0 0 0 0 0 0) * (word 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958) = (word 1330217823 1617692616 1509482319 1027981395 1259996450 1179563340 1214767057 971651831) := by
  exact scalar_horner_cells 812126137 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958 1330217823 1617692616 1509482319 1027981395 1259996450 1179563340 1214767057 971651831
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1007268961765846990) 1330217823 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (546591506685772704) 1617692616 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (930577070313224571) 1509482319 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (845837410218260234) 1027981395 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (607924414527993105) 1259996450 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1037137117660407775) 1179563340 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (664303595452610206) 1214767057 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (278904385938685656) 971651831 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_1Odd : (word 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642) + (word 812126137 0 0 0 0 0 0 0) * (word 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752) = (word 626420328 682865499 384957335 1125624734 11741565 1431707112 410826181 1480647488) := by
  exact scalar_horner_cells 812126137 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752 626420328 682865499 384957335 1125624734 11741565 1431707112 410826181 1480647488
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (476656972005609581) 626420328 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1118862867230471080) 682865499 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (264056013401735296) 384957335 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1595521634348748460) 1125624734 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1219249699762724660) 11741565 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1104584408124199571) 1431707112 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (762331324724020523) 410826181 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1401967464720846666) 1480647488 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_1Join : (word 1330217823 1617692616 1509482319 1027981395 1259996450 1179563340 1214767057 971651831) + (word 1932208169 0 0 0 0 0 0 0) * (word 626420328 682865499 384957335 1125624734 11741565 1431707112 410826181 1480647488) = (word 64030816 522331555 34334470 952684498 99050966 1887822855 1306988865 989375968) := by
  exact scalar_horner_cells 1932208169 1330217823 1617692616 1509482319 1027981395 1259996450 1179563340 1214767057 971651831 626420328 682865499 384957335 1125624734 11741565 1431707112 410826181 1480647488 64030816 522331555 34334470 952684498 99050966 1887822855 1306988865 989375968
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1210374476319477255) 64030816 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1319438297113753947) 522331555 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (743817708912951934) 34334470 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2174941307291233441) 952684498 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (22687149069840935) 99050966 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2766356178601361268) 1887822855 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (793801704182039646) 1306988865 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2860919172694581303) 989375968 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_1 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) (word 812126137 0 0 0 0 0 0 0) = (word 64030816 522331555 34334470 952684498 99050966 1887822855 1306988865 989375968) := by
  rw [natural_eval_four (n := 1),SecondEncoder20Double4,SecondEncoder20Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1932208169 0 0 0 0 0 0 0)*b) SecondEncoder20N2_1Even SecondEncoder20N2_1Odd) SecondEncoder20N2_1Join
theorem SecondEncoder20N2_5Even : (word 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055) + (word 812126137 0 0 0 0 0 0 0) * (word 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331) = (word 1996363524 774475745 474208689 1192853762 120105140 1259109734 379741334 1093307028) := by
  exact scalar_horner_cells 812126137 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331 1996363524 774475745 474208689 1192853762 120105140 1259109734 379741334 1093307028
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1109206068375106799) 1996363524 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (411912597201927995) 774475745 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (596532122516536341) 474208689 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1025592378731412311) 1192853762 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (918955991232877950) 120105140 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (54674146785231285) 1259109734 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1261005775889918065) 379741334 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1411864503497958402) 1093307028 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_5Odd : (word 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285) + (word 812126137 0 0 0 0 0 0 0) * (word 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097) = (word 643892303 674174996 1422435040 1002892461 237462369 1702615373 535910364 2006391985) := by
  exact scalar_horner_cells 812126137 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097 643892303 674174996 1422435040 1002892461 237462369 1702615373 535910364 2006391985
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1283925448211705222) 643892303 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (687993142004587480) 674174996 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (758114108087069017) 1422435040 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1352938108332128408) 1002892461 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (156073405837372290) 237462369 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (401949790131442405) 1702615373 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (863835315552873619) 535910364 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1734803836128761574) 2006391985 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_5Join : (word 1996363524 774475745 474208689 1192853762 120105140 1259109734 379741334 1093307028) + (word 1932208169 0 0 0 0 0 0 0) * (word 643892303 674174996 1422435040 1002892461 237462369 1702615373 535910364 2006391985) = (word 503396909 620455717 1371654119 482889968 1141236786 1477758825 481652955 1160700158) := by
  exact scalar_horner_cells 1932208169 1996363524 774475745 474208689 1192853762 120105140 1259109734 379741334 1093307028 643892303 674174996 1422435040 1002892461 237462369 1702615373 535910364 2006391985 503396909 620455717 1371654119 482889968 1141236786 1477758825 481652955 1160700158
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1244133969809186731) 503396909 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1302646435381218069) 620455717 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2748440604634050449) 1371654119 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1937797006965567671) 482889968 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (458826729331997501) 1141236786 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3289807333634691771) 1477758825 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1035490383552304850) 481652955 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3876766984726432493) 1160700158 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_5 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) (word 812126137 0 0 0 0 0 0 0) = (word 503396909 620455717 1371654119 482889968 1141236786 1477758825 481652955 1160700158) := by
  rw [natural_eval_four (n := 1),SecondEncoder20Double4,SecondEncoder20Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1932208169 0 0 0 0 0 0 0)*b) SecondEncoder20N2_5Even SecondEncoder20N2_5Odd) SecondEncoder20N2_5Join
theorem SecondEncoder20N2_9Even : (word 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041) + (word 812126137 0 0 0 0 0 0 0) * (word 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747) = (word 2044761160 756919993 862290169 1936103792 1579988808 137575600 1170947066 950670219) := by
  exact scalar_horner_cells 812126137 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747 2044761160 756919993 862290169 1936103792 1579988808 137575600 1170947066 950670219
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (746622659573809556) 2044761160 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (405754932639735501) 756919993 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1572603160323652733) 862290169 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (548944927890480239) 1936103792 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (877703982885126410) 1579988808 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (465785855244869927) 137575600 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1058781472185918387) 1170947066 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1276477730417551380) 950670219 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_9Odd : (word 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742) + (word 812126137 0 0 0 0 0 0 0) * (word 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285) = (word 746607442 331828072 1077036503 461671181 1189839935 858035134 947744397 735810848) := by
  exact scalar_horner_cells 812126137 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285 746607442 331828072 1077036503 461671181 1189839935 858035134 947744397 735810848
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1520733778648685745) 746607442 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1385270849083562601) 331828072 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (269814646112067548) 1077036503 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (211725047489111407) 461671181 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1607937807186816618) 1189839935 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1044575650652253108) 858035134 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1656588441229633979) 947744397 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1451799957296114787) 735810848 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_9Join : (word 2044761160 756919993 862290169 1936103792 1579988808 137575600 1170947066 950670219) + (word 1932208169 0 0 0 0 0 0 0) * (word 746607442 331828072 1077036503 461671181 1189839935 858035134 947744397 735810848) = (word 608372825 1880406856 1614551087 1548501660 1240678287 1225961776 111850943 569902893) := by
  exact scalar_horner_cells 1932208169 2044761160 756919993 862290169 1936103792 1579988808 137575600 1170947066 950670219 746607442 331828072 1077036503 461671181 1189839935 858035134 947744397 735810848 608372825 1880406856 1614551087 1548501660 1240678287 1225961776 111850943 569902893
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1442601000513354858) 608372825 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (641160912178840161) 1880406856 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2081058730270083176) 1614551087 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (892044829256181381) 1548501660 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2299018443789417823) 1240678287 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1657902495341385246) 1225961776 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1831239467178326159) 111850943 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1421739732295087531) 569902893 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_9 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) (word 812126137 0 0 0 0 0 0 0) = (word 608372825 1880406856 1614551087 1548501660 1240678287 1225961776 111850943 569902893) := by
  rw [natural_eval_four (n := 1),SecondEncoder20Double4,SecondEncoder20Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1932208169 0 0 0 0 0 0 0)*b) SecondEncoder20N2_9Even SecondEncoder20N2_9Odd) SecondEncoder20N2_9Join
theorem SecondEncoder20N2_13Even : (word 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509) + (word 812126137 0 0 0 0 0 0 0) * (word 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963) = (word 283027225 1153897210 997186738 1510567249 69697892 972162596 387308620 1555290755) := by
  exact scalar_horner_cells 812126137 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963 283027225 1153897210 997186738 1510567249 69697892 972162596 387308620 1555290755
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1590292424926360071) 283027225 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1489805455431392932) 1153897210 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1352656912522717211) 997186738 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1538730188443228009) 1510567249 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1540043834961483257) 69697892 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (538058559225783123) 972162596 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (263468255719837269) 387308620 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1319539270680311440) 1555290755 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_13Odd : (word 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964) + (word 812126137 0 0 0 0 0 0 0) * (word 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140) = (word 1867964044 1587428431 1600364382 1340810882 671907093 577507908 686837950 1352307841) := by
  exact scalar_horner_cells 812126137 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140 1867964044 1587428431 1600364382 1340810882 671907093 577507908 686837950 1352307841
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (308563629228582036) 1867964044 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (459229413026772704) 1587428431 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (963571305509357920) 1600364382 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (904606871796549682) 1340810882 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1662804411826933114) 671907093 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (962771411925150533) 577507908 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (193964868327316660) 686837950 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (916584352327523144) 1352307841 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_13Join : (word 283027225 1153897210 997186738 1510567249 69697892 972162596 387308620 1555290755) + (word 1932208169 0 0 0 0 0 0 0) * (word 1867964044 1587428431 1600364382 1340810882 671907093 577507908 686837950 1352307841) = (word 574603669 418522281 1743306068 175447759 2000849636 1551910540 1089482968 433773009) := by
  exact scalar_horner_cells 1932208169 283027225 1153897210 997186738 1510567249 69697892 972162596 387308620 1555290755 1867964044 1587428431 1600364382 1340810882 671907093 577507908 686837950 1352307841 574603669 418522281 1743306068 175447759 2000849636 1551910540 1089482968 433773009
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3609295385498102661) 574603669 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3067242183234950049) 418522281 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3092237133274223296) 1743306068 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2590725740795062307) 175447759 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1298264373973340609) 2000849636 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1115865498471863048) 1551910540 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1327113898156522170) 1089482968 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2612940258938243884) 433773009 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_13 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) (word 812126137 0 0 0 0 0 0 0) = (word 574603669 418522281 1743306068 175447759 2000849636 1551910540 1089482968 433773009) := by
  rw [natural_eval_four (n := 1),SecondEncoder20Double4,SecondEncoder20Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1932208169 0 0 0 0 0 0 0)*b) SecondEncoder20N2_13Even SecondEncoder20N2_13Odd) SecondEncoder20N2_13Join
theorem SecondEncoder20N1_1Even : (word 64030816 522331555 34334470 952684498 99050966 1887822855 1306988865 989375968) + (word 364824593 0 0 0 0 0 0 0) * (word 503396909 620455717 1371654119 482889968 1141236786 1477758825 481652955 1160700158) = (word 1524103584 422003967 845958039 1750430558 658306985 668361880 881407619 1361108320) := by
  exact scalar_horner_cells 364824593 64030816 522331555 34334470 952684498 99050966 1887822855 1306988865 989375968 503396909 620455717 1371654119 482889968 1141236786 1477758825 481652955 1160700158 1524103584 422003967 845958039 1750430558 658306985 668361880 881407619 1361108320
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (183651572507413853) 1524103584 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (226357504951379736) 422003967 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (500413155735283037) 845958039 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (176170136992067522) 1750430558 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (416351246068129064) 658306985 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (539122763770606080) 668361880 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (175718844582111180) 881407619 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (423451963726761662) 1361108320 2147483647).mpr (by norm_num))
theorem SecondEncoder20N1_1Odd : (word 608372825 1880406856 1614551087 1548501660 1240678287 1225961776 111850943 569902893) + (word 364824593 0 0 0 0 0 0 0) * (word 574603669 418522281 1743306068 175447759 2000849636 1551910540 1089482968 433773009) = (word 623037740 1534597873 345594294 1754125211 257639595 206809869 2024995 640562959) := by
  exact scalar_horner_cells 364824593 608372825 1880406856 1614551087 1548501660 1240678287 1225961776 111850943 569902893 574603669 418522281 1743306068 175447759 2000849636 1551910540 1089482968 433773009 623037740 1534597873 345594294 1754125211 257639595 206809869 2024995 640562959
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (209629550287604542) 623037740 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (152687222707663489) 1534597873 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (636000928347081411) 345594294 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (64007658818438747) 1754125211 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (729959155348576435) 257639595 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (566175132353871996) 206809869 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (397470180492882967) 2024995 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (158251062032713230) 640562959 2147483647).mpr (by norm_num))
theorem SecondEncoder20N1_1Join : (word 1524103584 422003967 845958039 1750430558 658306985 668361880 881407619 1361108320) + (word 1183878722 0 0 0 0 0 0 0) * (word 623037740 1534597873 345594294 1754125211 257639595 206809869 2024995 640562959) = (word 1087913881 218947748 1467187452 723099343 662882059 174416209 1709768265 1930544583) := by
  exact scalar_horner_cells 1183878722 1524103584 422003967 845958039 1750430558 658306985 668361880 881407619 1361108320 623037740 1534597873 345594294 1754125211 257639595 206809869 2024995 640562959 1087913881 218947748 1467187452 723099343 662882059 174416209 1709768265 1930544583
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (737601124913071864) 1087913881 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1816777769093162273) 218947748 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (409141731957170307) 1467187452 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2076671514777090900) 723099343 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (305014035123504575) 662882059 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (244837804077069298) 174416209 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2397349374064009) 1709768265 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (758348858622566718) 1930544583 2147483647).mpr (by norm_num))
theorem SecondEncoder20N1_1 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) (word 364824593 0 0 0 0 0 0 0) = (word 1087913881 218947748 1467187452 723099343 662882059 174416209 1709768265 1930544583) := by
  rw [natural_eval_four (n := 4),SecondEncoder20Double2,SecondEncoder20Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+0) = 1+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder20N2_1]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+1) = 5+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder20N2_5]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+2) = 9+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder20N2_9]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+3) = 13+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder20N2_13]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1183878722 0 0 0 0 0 0 0)*b) SecondEncoder20N1_1Even SecondEncoder20N1_1Odd) SecondEncoder20N1_1Join
theorem SecondEncoder20N2_2Even : (word 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473) + (word 812126137 0 0 0 0 0 0 0) * (word 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432) = (word 25104243 1758050188 495467668 218285853 1314737832 189235506 1088221502 1755594804) := by
  exact scalar_horner_cells 812126137 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432 25104243 1758050188 495467668 218285853 1314737832 189235506 1088221502 1755594804
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (984030881002756532) 25104243 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1630016924648456201) 1758050188 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1616756699344436550) 495467668 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1440849177453325754) 218285853 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (142877723346737560) 1314737832 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1045580758229595360) 189235506 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (521085312452421781) 1088221502 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (862220052587728657) 1755594804 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_2Odd : (word 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874) + (word 812126137 0 0 0 0 0 0 0) * (word 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147) = (word 1801560167 29804756 993748677 316014885 772507767 1386916996 2032168065 1947476513) := by
  exact scalar_horner_cells 812126137 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147 1801560167 29804756 993748677 316014885 772507767 1386916996 2032168065 1947476513
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1404679053988120599) 1801560167 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1604748818580790203) 29804756 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (379307267309454047) 993748677 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1510946780410680566) 316014885 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (578808467829742079) 772507767 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (737024169370570077) 1386916996 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (521403512490795275) 2032168065 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1046757619681098013) 1947476513 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_2Join : (word 25104243 1758050188 495467668 218285853 1314737832 189235506 1088221502 1755594804) + (word 1932208169 0 0 0 0 0 0 0) * (word 1801560167 29804756 993748677 316014885 772507767 1386916996 2032168065 1947476513) = (word 203211404 976630597 1501352192 1654676702 99853477 69138587 1370059337 472848727) := by
  exact scalar_horner_cells 1932208169 25104243 1758050188 495467668 218285853 1314737832 189235506 1088221502 1755594804 1801560167 29804756 993748677 316014885 772507767 1386916996 2032168065 1947476513 203211404 976630597 1501352192 1654676702 99853477 69138587 1370059337 472848727
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3480989271647508466) 203211404 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (57588994776301952) 976630597 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1920129312127810081) 1501352192 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (610606542540881418) 1654676702 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1492645819328086455) 99853477 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2679812349585375830) 69138587 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3926571737062144487) 1370059337 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3762930029109829501) 472848727 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_2 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) (word 812126137 0 0 0 0 0 0 0) = (word 203211404 976630597 1501352192 1654676702 99853477 69138587 1370059337 472848727) := by
  rw [natural_eval_four (n := 1),SecondEncoder20Double4,SecondEncoder20Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1932208169 0 0 0 0 0 0 0)*b) SecondEncoder20N2_2Even SecondEncoder20N2_2Odd) SecondEncoder20N2_2Join
theorem SecondEncoder20N2_6Even : (word 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071) + (word 812126137 0 0 0 0 0 0 0) * (word 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243) = (word 168506346 1735781477 1069250755 2119831554 1737067807 1471235648 1807997699 1006395958) := by
  exact scalar_horner_cells 812126137 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243 168506346 1735781477 1069250755 2119831554 1737067807 1471235648 1807997699 1006395958
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1137297158399735919) 168506346 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (343273525394461054) 1735781477 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1419739918712937701) 1069250755 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (83856017309711054) 2119831554 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (86948507195260598) 1737067807 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (957993749183091142) 1471235648 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (895987444135328601) 1807997699 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (653307759564577362) 1006395958 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_6Odd : (word 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363) + (word 812126137 0 0 0 0 0 0 0) * (word 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641) = (word 803016310 1645563060 1831618657 687259914 1124346765 979789514 28186541 1794698317) := by
  exact scalar_horner_cells 812126137 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641 803016310 1645563060 1831618657 687259914 1124346765 979789514 28186541 1794698317
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1645867221319055213) 803016310 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1096146902139319579) 1645563060 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (524899353674556933) 1831618657 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (155509971002706445) 687259914 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1094192279182473060) 1124346765 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1622519266037052784) 979789514 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1725791435842100055) 28186541 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1251251382594191180) 1794698317 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_6Join : (word 168506346 1735781477 1069250755 2119831554 1737067807 1471235648 1807997699 1006395958) + (word 1932208169 0 0 0 0 0 0 0) * (word 803016310 1645563060 1831618657 687259914 1124346765 979789514 28186541 1794698317) = (word 1503114005 123177490 1151848565 730991563 771614275 1755381165 384477185 1794439176) := by
  exact scalar_horner_cells 1932208169 168506346 1735781477 1069250755 2119831554 1737067807 1471235648 1807997699 1006395958 803016310 1645563060 1831618657 687259914 1124346765 979789514 28186541 1794698317 1503114005 123177490 1151848565 730991563 771614275 1755381165 384477185 1794439176
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1551594674190742736) 1503114005 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3179570388872418617) 123177490 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3539068532617459788) 1151848565 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1327929222176869020) 730991563 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2172472005858791092) 771614275 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1893157304322575514) 1755381165 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (54462266584051128) 384477185 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3467730750004347531) 1794439176 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_6 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) (word 812126137 0 0 0 0 0 0 0) = (word 1503114005 123177490 1151848565 730991563 771614275 1755381165 384477185 1794439176) := by
  rw [natural_eval_four (n := 1),SecondEncoder20Double4,SecondEncoder20Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1932208169 0 0 0 0 0 0 0)*b) SecondEncoder20N2_6Even SecondEncoder20N2_6Odd) SecondEncoder20N2_6Join
theorem SecondEncoder20N2_10Even : (word 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547) + (word 812126137 0 0 0 0 0 0 0) * (word 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058) = (word 540790091 1787174841 625994680 1653591540 1726160618 918932915 1146651284 1008527420) := by
  exact scalar_horner_cells 812126137 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058 540790091 1787174841 625994680 1653591540 1726160618 918932915 1146651284 1008527420
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (875107066378832592) 540790091 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1514967779654607203) 1787174841 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1313769064943388598) 625994680 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (153792844044896871) 1653591540 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1118879936473792555) 1726160618 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1087200370722654143) 918932915 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (184676525272485360) 1146651284 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1172620044007436493) 1008527420 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_10Odd : (word 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010) + (word 812126137 0 0 0 0 0 0 0) * (word 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762) = (word 797630394 1824999979 1655945323 1811461335 811778062 854430900 1484158799 1700995177) := by
  exact scalar_horner_cells 812126137 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762 797630394 1824999979 1655945323 1811461335 811778062 854430900 1484158799 1700995177
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (749006773196741720) 797630394 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1076060480598535055) 1824999979 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1015039756222295516) 1655945323 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (734420154747082333) 1811461335 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1716725471485144733) 811778062 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1055813168432911293) 854430900 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (81226493815247150) 1484158799 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1647798866577641404) 1700995177 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_10Join : (word 540790091 1787174841 625994680 1653591540 1726160618 918932915 1146651284 1008527420) + (word 1932208169 0 0 0 0 0 0 0) * (word 797630394 1824999979 1655945323 1811461335 811778062 854430900 1484158799 1700995177) = (word 1030979240 572551764 1823534051 1609119306 1285102096 35479020 1221802234 1844035400) := by
  exact scalar_horner_cells 1932208169 540790091 1787174841 625994680 1653591540 1726160618 918932915 1146651284 1008527420 797630394 1824999979 1655945323 1811461335 811778062 854430900 1484158799 1700995177 1030979240 572551764 1823534051 1609119306 1285102096 35479020 1221802234 1844035400
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1541187963670278677) 1030979240 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3526279869635803292) 572551764 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3199631081143938267) 1823534051 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3500120390968237155) 1609119306 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1568524204537549096) 1285102096 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1650938365744955015) 35479020 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2867703756667680315) 1221802234 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3286676777437528333) 1844035400 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_10 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) (word 812126137 0 0 0 0 0 0 0) = (word 1030979240 572551764 1823534051 1609119306 1285102096 35479020 1221802234 1844035400) := by
  rw [natural_eval_four (n := 1),SecondEncoder20Double4,SecondEncoder20Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1932208169 0 0 0 0 0 0 0)*b) SecondEncoder20N2_10Even SecondEncoder20N2_10Odd) SecondEncoder20N2_10Join
theorem SecondEncoder20N2_14Even : (word 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597) + (word 812126137 0 0 0 0 0 0 0) * (word 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208) = (word 1118799512 742320689 723775084 343515908 578083743 2129434682 93263532 2101079931) := by
  exact scalar_horner_cells 812126137 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208 1118799512 742320689 723775084 343515908 578083743 2129434682 93263532 2101079931
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (815785519857993057) 1118799512 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (830477872449848254) 742320689 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1271490113521152865) 723775084 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1163483864076555826) 343515908 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1183434582244723880) 578083743 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (128742351141720898) 2129434682 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1310156556682255815) 93263532 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (793257367263740093) 2101079931 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_14Odd : (word 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824) + (word 812126137 0 0 0 0 0 0 0) * (word 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825) = (word 579198147 497682543 1668463822 399778884 459879221 525275523 540591342 1920585549) := by
  exact scalar_horner_cells 812126137 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825 579198147 497682543 1668463822 399778884 459879221 525275523 540591342 1920585549
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (694323751902274871) 579198147 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (764263488862526783) 497682543 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (830838489567413862) 1668463822 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1138915936099084351) 399778884 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (861000312792771779) 459879221 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (780141351615845545) 525275523 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1251149848313254045) 540591342 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1503307059548924849) 1920585549 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_14Join : (word 1118799512 742320689 723775084 343515908 578083743 2129434682 93263532 2101079931) + (word 1932208169 0 0 0 0 0 0 0) * (word 579198147 497682543 1668463822 399778884 459879221 525275523 540591342 1920585549) = (word 24068600 1612799993 538507467 1140503355 2011109646 1132426836 677621478 722547687) := by
  exact scalar_horner_cells 1932208169 1118799512 742320689 723775084 343515908 578083743 2129434682 93263532 2101079931 579198147 497682543 1668463822 399778884 459879221 525275523 540591342 1920585549 24068600 1612799993 538507467 1140503355 2011109646 1132426836 677621478 722547687
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1119131392221862355) 24068600 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (961626275895614456) 1612799993 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3223819427273137002) 538507467 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (772456025802019304) 1140503355 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (888582388147640092) 2011109646 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1014941658645782069) 1132426836 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1044535007196336330) 677621478 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3710971089142229712) 722547687 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_14 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) (word 812126137 0 0 0 0 0 0 0) = (word 24068600 1612799993 538507467 1140503355 2011109646 1132426836 677621478 722547687) := by
  rw [natural_eval_four (n := 1),SecondEncoder20Double4,SecondEncoder20Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1932208169 0 0 0 0 0 0 0)*b) SecondEncoder20N2_14Even SecondEncoder20N2_14Odd) SecondEncoder20N2_14Join
theorem SecondEncoder20N1_2Even : (word 203211404 976630597 1501352192 1654676702 99853477 69138587 1370059337 472848727) + (word 364824593 0 0 0 0 0 0 0) * (word 1503114005 123177490 1151848565 730991563 771614275 1755381165 384477185 1794439176) = (word 887520137 260029577 1593634145 1335534636 1547598755 1177244984 1948387853 1750429021) := by
  exact scalar_horner_cells 364824593 203211404 976630597 1501352192 1654676702 99853477 69138587 1370059337 472848727 1503114005 123177490 1151848565 730991563 771614275 1755381165 384477185 1794439176 887520137 260029577 1593634145 1335534636 1547598755 1177244984 1948387853 1750429021
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (548372955309936369) 887520137 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (44938178632642167) 260029577 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (420222685425111237) 1593634145 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (266683701112585561) 1335534636 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (281503863929718552) 1547598755 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (640406219150129432) 1177244984 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (140266733905470042) 1948387853 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (654655542520304095) 1750429021 2147483647).mpr (by norm_num))
theorem SecondEncoder20N1_2Odd : (word 1030979240 572551764 1823534051 1609119306 1285102096 35479020 1221802234 1844035400) + (word 364824593 0 0 0 0 0 0 0) * (word 24068600 1612799993 538507467 1140503355 2011109646 1132426836 677621478 722547687) = (word 263128151 1333074791 1674967404 669755648 1623062688 1406492061 195433483 979217661) := by
  exact scalar_horner_cells 364824593 1030979240 572551764 1823534051 1609119306 1285102096 35479020 1221802234 1844035400 24068600 1612799993 538507467 1140503355 2011109646 1132426836 677621478 722547687 263128151 1333074791 1674967404 669755648 1623062688 1406492061 195433483 979217661
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (8780818230059040) 263128151 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (588389101609179613) 1333074791 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (196460769299269982) 1674967404 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (416083673912128821) 669755648 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (733702259365426174) 1623062688 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (413137159581456768) 1406492061 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (247212981141210688) 195433483 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (263603167676901791) 979217661 2147483647).mpr (by norm_num))
theorem SecondEncoder20N1_2Join : (word 887520137 260029577 1593634145 1335534636 1547598755 1177244984 1948387853 1750429021) + (word 1183878722 0 0 0 0 0 0 0) * (word 263128151 1333074791 1674967404 669755648 1623062688 1406492061 195433483 979217661) = (word 402868394 1084339745 1481303886 2015112212 2088139287 27388442 1655523746 116228467) := by
  exact scalar_horner_cells 1183878722 887520137 260029577 1593634145 1335534636 1547598755 1177244984 1948387853 1750429021 263128151 1333074791 1674967404 669755648 1623062688 1406492061 195433483 979217661 402868394 1084339745 1481303886 2015112212 2088139287 27388442 1655523746 116228467
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (311511820015623159) 402868394 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1578198880159526679) 1084339745 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1982958271232811833) 1481303886 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (792909461942056492) 2015112212 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1921509382342923491) 2088139287 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1665116024857071026) 27388442 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (231369544038436579) 1655523746 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1159274954814938263) 116228467 2147483647).mpr (by norm_num))
theorem SecondEncoder20N1_2 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) (word 364824593 0 0 0 0 0 0 0) = (word 402868394 1084339745 1481303886 2015112212 2088139287 27388442 1655523746 116228467) := by
  rw [natural_eval_four (n := 4),SecondEncoder20Double2,SecondEncoder20Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+0) = 2+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder20N2_2]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+1) = 6+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder20N2_6]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+2) = 10+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder20N2_10]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+3) = 14+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder20N2_14]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1183878722 0 0 0 0 0 0 0)*b) SecondEncoder20N1_2Even SecondEncoder20N1_2Odd) SecondEncoder20N1_2Join
theorem SecondEncoder20N2_3Even : (word 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197) + (word 812126137 0 0 0 0 0 0 0) * (word 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545) = (word 1695874206 571003896 1808831908 336054358 38656896 387563448 653988154 106618966) := by
  exact scalar_horner_cells 812126137 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545 1695874206 571003896 1808831908 336054358 38656896 387563448 653988154 106618966
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (613990216600539884) 1695874206 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1533954856035118167) 571003896 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1601979962319557905) 1808831908 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1681569598192452366) 336054358 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (540939244395970751) 38656896 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1164216744454749644) 387563448 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (871295499914454002) 653988154 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (785942009470413862) 106618966 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_3Odd : (word 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592) + (word 812126137 0 0 0 0 0 0 0) * (word 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735) = (word 950778237 1490657049 859274993 1456310069 1337837618 773699403 1913368873 1573295118) := by
  exact scalar_horner_cells 812126137 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735 950778237 1490657049 859274993 1456310069 1337837618 773699403 1913368873 1573295118
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1001701730290644136) 950778237 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (625597288197946435) 1490657049 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (240699017511123451) 859274993 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (106154419537265010) 1456310069 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1320600501046630881) 1337837618 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (145632227065262033) 773699403 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (817589059023691604) 1913368873 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1476489770896686287) 1573295118 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_3Join : (word 1695874206 571003896 1808831908 336054358 38656896 387563448 653988154 106618966) + (word 1932208169 0 0 0 0 0 0 0) * (word 950778237 1490657049 859274993 1456310069 1337837618 773699403 1913368873 1573295118) = (word 1334681026 568570086 253342465 1796449172 1293951013 1117196764 1376308652 251973051) := by
  exact scalar_horner_cells 1932208169 1695874206 571003896 1808831908 336054358 38656896 387563448 653988154 106618966 950778237 1490657049 859274993 1456310069 1337837618 773699403 1913368873 1573295118 1334681026 568570086 253342465 1796449172 1293951013 1117196764 1376308652 251973051
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1837101478134692259) 1334681026 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2880259727826237177) 568570086 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1660298162700849725) 253342465 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2813894212254808019) 1796449172 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2584980774333758338) 1293951013 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1494948307214586555) 1117196764 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3697026967374911691) 1376308652 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3039933679354037908) 251973051 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_3 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) (word 812126137 0 0 0 0 0 0 0) = (word 1334681026 568570086 253342465 1796449172 1293951013 1117196764 1376308652 251973051) := by
  rw [natural_eval_four (n := 1),SecondEncoder20Double4,SecondEncoder20Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1932208169 0 0 0 0 0 0 0)*b) SecondEncoder20N2_3Even SecondEncoder20N2_3Odd) SecondEncoder20N2_3Join
theorem SecondEncoder20N2_7Even : (word 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856) + (word 812126137 0 0 0 0 0 0 0) * (word 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086) = (word 1788617088 203026322 1580985295 319881915 1434240594 1577533993 1062019764 572767099) := by
  exact scalar_horner_cells 812126137 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086 1788617088 203026322 1580985295 319881915 1434240594 1577533993 1062019764 572767099
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1098882607470090671) 1788617088 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (594357421390611896) 203026322 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (54542993838333615) 1580985295 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1315531367027415325) 319881915 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (191880407630307813) 1434240594 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1026153218092826709) 1577533993 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (676423602161507159) 1062019764 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (624797132725700638) 572767099 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_7Odd : (word 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752) + (word 812126137 0 0 0 0 0 0 0) * (word 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067) = (word 2106416637 769208229 1769291548 619907257 482299169 691079220 1986959844 1670957192) := by
  exact scalar_horner_cells 812126137 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067 2106416637 769208229 1769291548 619907257 482299169 691079220 1986959844 1670957192
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (733418347478261194) 2106416637 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1164735173158583989) 769208229 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1637545759660427450) 1769291548 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (463341750901459709) 619907257 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (762803747575513394) 482299169 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (600336085071389498) 691079220 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (750258772384657699) 1986959844 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (740191308601976931) 1670957192 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_7Join : (word 1788617088 203026322 1580985295 319881915 1434240594 1577533993 1062019764 572767099) + (word 1932208169 0 0 0 0 0 0 0) * (word 2106416637 769208229 1769291548 619907257 482299169 691079220 1986959844 1670957192) = (word 2120617561 474738470 544623737 715923311 899012912 32875330 787133644 359002625) := by
  exact scalar_horner_cells 1932208169 1788617088 203026322 1580985295 319881915 1434240594 1577533993 1062019764 572767099 2106416637 769208229 1769291548 619907257 482299169 691079220 1986959844 1670957192 2120617561 474738470 544623737 715923311 899012912 32875330 787133644 359002625
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4070035435117524741) 2120617561 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1486270423938849023) 474738470 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3418639583969240907) 544623737 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1197789866317664348) 715923311 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (931902395677952155) 899012912 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1335308915887682173) 32875330 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3839220043113785400) 787133644 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3228637137004468547) 359002625 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_7 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) (word 812126137 0 0 0 0 0 0 0) = (word 2120617561 474738470 544623737 715923311 899012912 32875330 787133644 359002625) := by
  rw [natural_eval_four (n := 1),SecondEncoder20Double4,SecondEncoder20Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1932208169 0 0 0 0 0 0 0)*b) SecondEncoder20N2_7Even SecondEncoder20N2_7Odd) SecondEncoder20N2_7Join
theorem SecondEncoder20N2_11Even : (word 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563) + (word 812126137 0 0 0 0 0 0 0) * (word 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138) = (word 56455763 951320662 1216296189 1493262386 1433335063 690211926 1987465467 106215264) := by
  exact scalar_horner_cells 812126137 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138 56455763 951320662 1216296189 1493262386 1433335063 690211926 1987465467 106215264
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1088218564871663689) 56455763 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (872088525120434317) 951320662 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (422960438934889583) 1216296189 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1551924808989428074) 1493262386 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (486341683826346681) 1433335063 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1010365600332560388) 690211926 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1640527650444126866) 1987465467 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1654347345781448469) 106215264 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_11Odd : (word 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091) + (word 812126137 0 0 0 0 0 0 0) * (word 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183) = (word 794842074 1634505421 1789298488 607247598 1551903950 131408013 252088704 564085097) := by
  exact scalar_horner_cells 812126137 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183 794842074 1634505421 1789298488 607247598 1551903950 131408013 252088704 564085097
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1130935464207617082) 794842074 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (375963818447941786) 1634505421 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (294751718707048696) 1789298488 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1369923350669555935) 607247598 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (64808515397725902) 1551903950 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1471737244262583833) 131408013 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (355603019949661024) 252088704 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (106723269883261162) 564085097 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_11Join : (word 56455763 951320662 1216296189 1493262386 1433335063 690211926 1987465467 106215264) + (word 1932208169 0 0 0 0 0 0 0) * (word 794842074 1634505421 1789298488 607247598 1551903950 131408013 252088704 564085097) = (word 1428387020 1629417498 547958746 370012906 281717356 219621944 1665439264 284296194) := by
  exact scalar_horner_cells 1932208169 56455763 951320662 1216296189 1493262386 1433335063 690211926 1987465467 106215264 794842074 1634505421 1789298488 607247598 1551903950 131408013 252088704 564085097 1428387020 1629417498 547958746 370012906 281717356 219621944 1665439264 284296194
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1535800348504158269) 1428387020 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3158204727682304811) 1629417498 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3457297156509244661) 547958746 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1173328770954490448) 370012906 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2998601491126702613) 281717356 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (253907636880870123) 219621944 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (487087855168888443) 1665439264 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1089929832540772657) 284296194 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_11 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) (word 812126137 0 0 0 0 0 0 0) = (word 1428387020 1629417498 547958746 370012906 281717356 219621944 1665439264 284296194) := by
  rw [natural_eval_four (n := 1),SecondEncoder20Double4,SecondEncoder20Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1932208169 0 0 0 0 0 0 0)*b) SecondEncoder20N2_11Even SecondEncoder20N2_11Odd) SecondEncoder20N2_11Join
theorem SecondEncoder20N2_15Even : (word 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518) + (word 812126137 0 0 0 0 0 0 0) * (word 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376) = (word 928209372 1190898800 1966600656 1998846087 1173724154 1129191519 1464394921 1221904567) := by
  exact scalar_horner_cells 812126137 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376 928209372 1190898800 1966600656 1998846087 1173724154 1129191519 1464394921 1221904567
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1440299525428832329) 928209372 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1503369900633200261) 1190898800 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1319632061712524564) 1966600656 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (738773424261999488) 1998846087 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1690684133808313204) 1173724154 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (852627388539064368) 1129191519 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1189381929569735561) 1464394921 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (76620347288608030) 1221904567 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_15Odd : (word 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715) + (word 812126137 0 0 0 0 0 0 0) * (word 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641) = (word 2115696004 1455174711 1584960511 938891280 2073548813 1878497568 640291056 425331275) := by
  exact scalar_horner_cells 812126137 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641 2115696004 1455174711 1584960511 938891280 2073548813 1878497568 640291056 425331275
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (26173408251280478) 2115696004 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1666792940430224773) 1455174711 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1277584713774713585) 1584960511 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1555635005194560633) 938891280 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (258186553588535667) 2073548813 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (178158455721669833) 1878497568 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (954468333970532647) 640291056 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (932080125245863532) 425331275 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_15Join : (word 928209372 1190898800 1966600656 1998846087 1173724154 1129191519 1464394921 1221904567) + (word 1932208169 0 0 0 0 0 0 0) * (word 2115696004 1455174711 1584960511 938891280 2073548813 1878497568 640291056 425331275) = (word 446957877 1536161433 729590981 409257095 1533826549 1593889377 1364313196 1816434733) := by
  exact scalar_horner_cells 1932208169 928209372 1190898800 1966600656 1998846087 1173724154 1129191519 1464394921 1221904567 2115696004 1455174711 1584960511 938891280 2073548813 1878497568 640291056 425331275 446957877 1536161433 729590981 409257095 1533826549 1593889377 1364313196 1816434733
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4087965102977666048) 446957877 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2811700465107312959) 1536161433 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3062473648863215015) 729590981 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1814133403017712407) 409257095 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4006527956472577551) 1533826549 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3629648347465424511) 1593889377 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1237175610405231385) 1364313196 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (821828565308090042) 1816434733 2147483647).mpr (by norm_num))
theorem SecondEncoder20N2_15 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) (word 812126137 0 0 0 0 0 0 0) = (word 446957877 1536161433 729590981 409257095 1533826549 1593889377 1364313196 1816434733) := by
  rw [natural_eval_four (n := 1),SecondEncoder20Double4,SecondEncoder20Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1932208169 0 0 0 0 0 0 0)*b) SecondEncoder20N2_15Even SecondEncoder20N2_15Odd) SecondEncoder20N2_15Join
theorem SecondEncoder20N1_3Even : (word 1334681026 568570086 253342465 1796449172 1293951013 1117196764 1376308652 251973051) + (word 364824593 0 0 0 0 0 0 0) * (word 2120617561 474738470 544623737 715923311 899012912 32875330 787133644 359002625) = (word 2014395667 1992746137 1459952108 800213325 410746919 1623437749 1077845659 1429947973) := by
  exact scalar_horner_cells 364824593 1334681026 568570086 253342465 1796449172 1293951013 1117196764 1376308652 251973051 2120617561 474738470 544623737 715923311 899012912 32875330 787133644 359002625 2014395667 1992746137 1459952108 800213325 410746919 1623437749 1077845659 1429947973
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (773653439935158699) 2014395667 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (173196269667762796) 1992746137 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (198692133442506506) 1459952108 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (261186432351236595) 800213325 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (327982021016095829) 410746919 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (11993730004187454) 1623437749 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (287165712685215544) 1077845659 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (130972986803529676) 1429947973 2147483647).mpr (by norm_num))
theorem SecondEncoder20N1_3Odd : (word 1428387020 1629417498 547958746 370012906 281717356 219621944 1665439264 284296194) + (word 364824593 0 0 0 0 0 0 0) * (word 446957877 1536161433 729590981 409257095 1533826549 1593889377 1364313196 1816434733) = (word 1947604981 275902344 1434703440 1637833683 981586304 698525411 1562353664 221112066) := by
  exact scalar_horner_cells 364824593 1428387020 1629417498 547958746 370012906 281717356 219621944 1665439264 284296194 446957877 1536161433 729590981 409257095 1533826549 1593889377 1364313196 1816434733 1947604981 275902344 1434703440 1637833683 981586304 698525411 1562353664 221112066
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (163061226993056081) 1947604981 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (560429471205939267) 275902344 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (266172733247754479) 1434703440 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (149307053485750241) 1637833683 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (559577646753236913) 981586304 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (581490043470670505) 698525411 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (497735008120668492) 1562353664 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (662680062462084863) 221112066 2147483647).mpr (by norm_num))
theorem SecondEncoder20N1_3Join : (word 2014395667 1992746137 1459952108 800213325 410746919 1623437749 1077845659 1429947973) + (word 1183878722 0 0 0 0 0 0 0) * (word 1947604981 275902344 1434703440 1637833683 981586304 698525411 1562353664 221112066) = (word 1591508791 1553266460 537356060 1312318897 678008011 1575525057 8148271 899149160) := by
  exact scalar_horner_cells 1183878722 2014395667 1992746137 1459952108 800213325 410746919 1623437749 1077845659 1429947973 1947604981 275902344 1434703440 1637833683 981586304 698525411 1562353664 221112066 1591508791 1553266460 537356060 1312318897 678008011 1575525057 8148271 899149160
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2305728097881509949) 1591508791 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (326634916404270505) 1553266460 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1698514876456155788) 537356060 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1938996448278806451) 1312318897 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1162079139522970407) 678008011 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (826969372482642491) 1575525057 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1849637260126183067) 8148271 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (261769871544807625) 899149160 2147483647).mpr (by norm_num))
theorem SecondEncoder20N1_3 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) (word 364824593 0 0 0 0 0 0 0) = (word 1591508791 1553266460 537356060 1312318897 678008011 1575525057 8148271 899149160) := by
  rw [natural_eval_four (n := 4),SecondEncoder20Double2,SecondEncoder20Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+0) = 3+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder20N2_3]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+1) = 7+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder20N2_7]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+2) = 11+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder20N2_11]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+3) = 15+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder20N2_15]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1183878722 0 0 0 0 0 0 0)*b) SecondEncoder20N1_3Even SecondEncoder20N1_3Odd) SecondEncoder20N1_3Join
theorem SecondEncoder20N0_0Even : (word 924205649 254411213 24086521 1563376137 986980259 1442120894 778532985 1666494931) + (word 1486349469 0 0 0 0 0 0 0) * (word 1087913881 218947748 1467187452 723099343 662882059 174416209 1709768265 1930544583) = (word 1551508939 1910910289 1934705061 256097631 975423762 1187438717 207391985 694549844) := by
  exact scalar_horner_cells 1486349469 924205649 254411213 24086521 1563376137 986980259 1442120894 778532985 1666494931 1087913881 218947748 1467187452 723099343 662882059 174416209 1709768265 1930544583 1551508939 1910910289 1934705061 256097631 975423762 1187438717 207391985 694549844
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1617020220266284838) 1551508939 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (325432869232957025) 1910910289 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2180753290227749509) 1934705061 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1074778326065675004) 256097631 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (985274397391256930) 975423762 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (259243441074263915) 1187438717 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2541313153574334270) 207391985 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2869463917489371358) 694549844 2147483647).mpr (by norm_num))
theorem SecondEncoder20N0_0Odd : (word 402868394 1084339745 1481303886 2015112212 2088139287 27388442 1655523746 116228467) + (word 1486349469 0 0 0 0 0 0 0) * (word 1591508791 1553266460 537356060 1312318897 678008011 1575525057 8148271 899149160) = (word 1503883878 1437235527 475606094 885966280 1970344349 603132156 1373270416 570082917) := by
  exact scalar_horner_cells 1486349469 402868394 1084339745 1481303886 2015112212 2088139287 27388442 1655523746 116228467 1591508791 1553266460 537356060 1312318897 678008011 1575525057 8148271 899149160 1503883878 1437235527 475606094 885966280 1970344349 603132156 1373270416 570082917
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2365538246814550373) 1503883878 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2308696779120849485) 1437235527 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (798698895926236026) 475606094 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1950564497729727905) 885966280 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1007756849215735446) 1970344349 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2341780831895533175) 603132156 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (12111179929641845) 1373270416 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1336449876634024507) 570082917 2147483647).mpr (by norm_num))
theorem SecondEncoder20N0_0Join : (word 1551508939 1910910289 1934705061 256097631 975423762 1187438717 207391985 694549844) + (word 1432300991 0 0 0 0 0 0 0) * (word 1503883878 1437235527 475606094 885966280 1970344349 603132156 1373270416 570082917) = (word 103522102 551816184 813519252 1052641604 842002380 1687878920 794133548 1468305330) := by
  exact scalar_horner_cells 1432300991 1551508939 1910910289 1934705061 256097631 975423762 1187438717 207391985 694549844 1503883878 1437235527 475606094 885966280 1970344349 603132156 1373270416 570082917 103522102 551816184 813519252 1052641604 842002380 1687878920 794133548 1468305330
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2154014370359832037) 103522102 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2058553871533417546) 551816184 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (681211081696544215) 813519252 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1268970381092681111) 1052641604 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2822126164659373621) 842002380 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (863866785930205313) 1687878920 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1966936577955174241) 794133548 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (816530327665820591) 1468305330 2147483647).mpr (by norm_num))
theorem SecondEncoder20N0_0 : naturalEval (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) (word 1486349469 0 0 0 0 0 0 0) = (word 103522102 551816184 813519252 1052641604 842002380 1687878920 794133548 1468305330) := by
  rw [natural_eval_four (n := 16),SecondEncoder20Double0,SecondEncoder20Twice0]
  have hl0 : laneCoefficients 16 0 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+0) = 0+4*j.val
    omega
  rw [hl0]
  rw [SecondEncoder20N1_0]
  have hl1 : laneCoefficients 16 1 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+1) = 1+4*j.val
    omega
  rw [hl1]
  rw [SecondEncoder20N1_1]
  have hl2 : laneCoefficients 16 2 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+2) = 2+4*j.val
    omega
  rw [hl2]
  rw [SecondEncoder20N1_2]
  have hl3 : laneCoefficients 16 3 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+3) = 3+4*j.val
    omega
  rw [hl3]
  rw [SecondEncoder20N1_3]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1432300991 0 0 0 0 0 0 0)*b) SecondEncoder20N0_0Even SecondEncoder20N0_0Odd) SecondEncoder20N0_0Join
theorem SecondEncoder20Actual : ConcreteProjection.secondEncoder FinalMessageValues
    (parentIndex (pinnedQueries ⟨20,by omega⟩)) = Second20Value := by
  unfold ConcreteProjection.secondEncoder
  change naturalEval FinalMessageValues (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine16X ⟨17869,by omega⟩)) = _
  rw [SecondEncoder20X]
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1486349469:ZMod AspisCircleGroupOrder.P) = (word 1486349469 0 0 0 0 0 0 0) from embedded_scalar_word 1486349469,Second20Value]
  simpa only [Nat.one_mul,Nat.zero_add] using SecondEncoder20N0_0
#print axioms SecondEncoder20X
#print axioms SecondEncoder20Actual
end AspisRefine.PinnedArithmetic
