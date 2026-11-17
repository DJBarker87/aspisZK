import AspisPinnedSecondEncoder12
import AspisPinnedNaturalEvalCells
import AspisPinnedScalarHornerCells
import R1NaturalEmbedding
import AspisPinnedFinalCoordinates
import AspisPinnedSecondValue13
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 AspisCircleTensorBinding AspisCircleGroupOrder
open AspisRefine.Pinned
attribute [local irreducible] naturalEval FinalMessageValues word
theorem CirclePower1122344960 : (g^(1122344960:Nat)).val = (870985255,12773885) := by
  exact circle_power_even 561172480 1811256795 1092639419 870985255 12773885 CirclePower561172480 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2086790277481014464) 870985255 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3958101144297204210) 12773885 2147483647).mpr (by norm_num))
theorem SecondEncoder13X : AspisV5FriReleasedLineGeometry.storedLine16X ⟨54177,by omega⟩ = (870985255:ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine16X AspisV5FriReleasedLineGeometry.storedLine16Point AspisV5FriReleasedLineGeometry.line16Point
  change AspisCircleGroupOrder.X (g^(1122344960:Int)) = _
  exact circle_nat_coordinate 1122344960 870985255 12773885 CirclePower1122344960
theorem SecondEncoder13Double0 : doubledFactor ((word 870985255 0 0 0 0 0 0 0)) 1 = (word 223913553 0 0 0 0 0 0 0) := by
  have h : doubledFactor (870985255 : ZMod AspisCircleGroupOrder.P) 1 = 223913553 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1517230628854830049) 223913553 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (870985255:ZMod AspisCircleGroupOrder.P) = (word 870985255 0 0 0 0 0 0 0) from embedded_scalar_word 870985255,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (223913553:ZMod AspisCircleGroupOrder.P) = (word 223913553 0 0 0 0 0 0 0) from embedded_scalar_word 223913553] at hm
  exact hm
theorem SecondEncoder13Double1 : doubledFactor ((word 223913553 0 0 0 0 0 0 0)) 1 = (word 2118306204 0 0 0 0 0 0 0) := by
  have h : doubledFactor (223913553 : ZMod AspisCircleGroupOrder.P) 1 = 2118306204 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (100274558434167617) 2118306204 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (223913553:ZMod AspisCircleGroupOrder.P) = (word 223913553 0 0 0 0 0 0 0) from embedded_scalar_word 223913553,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (2118306204:ZMod AspisCircleGroupOrder.P) = (word 2118306204 0 0 0 0 0 0 0) from embedded_scalar_word 2118306204] at hm
  exact hm
theorem SecondEncoder13Double2 : doubledFactor ((word 2118306204 0 0 0 0 0 0 0)) 1 = (word 1065610665 0 0 0 0 0 0 0) := by
  have h : doubledFactor (2118306204 : ZMod AspisCircleGroupOrder.P) 1 = 1065610665 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (8974442347809779231) 1065610665 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (2118306204:ZMod AspisCircleGroupOrder.P) = (word 2118306204 0 0 0 0 0 0 0) from embedded_scalar_word 2118306204,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1065610665:ZMod AspisCircleGroupOrder.P) = (word 1065610665 0 0 0 0 0 0 0) from embedded_scalar_word 1065610665] at hm
  exact hm
theorem SecondEncoder13Double3 : doubledFactor ((word 1065610665 0 0 0 0 0 0 0)) 1 = (word 1245282042 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1065610665 : ZMod AspisCircleGroupOrder.P) 1 = 1245282042 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2271052178723484449) 1245282042 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1065610665:ZMod AspisCircleGroupOrder.P) = (word 1065610665 0 0 0 0 0 0 0) from embedded_scalar_word 1065610665,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1245282042:ZMod AspisCircleGroupOrder.P) = (word 1245282042 0 0 0 0 0 0 0) from embedded_scalar_word 1245282042] at hm
  exact hm
theorem SecondEncoder13Double4 : doubledFactor ((word 1245282042 0 0 0 0 0 0 0)) 1 = (word 2058568080 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1245282042 : ZMod AspisCircleGroupOrder.P) 1 = 2058568080 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3101454728255379527) 2058568080 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1245282042:ZMod AspisCircleGroupOrder.P) = (word 1245282042 0 0 0 0 0 0 0) from embedded_scalar_word 1245282042,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (2058568080:ZMod AspisCircleGroupOrder.P) = (word 2058568080 0 0 0 0 0 0 0) from embedded_scalar_word 2058568080] at hm
  exact hm
theorem SecondEncoder13Double5 : doubledFactor ((word 2058568080 0 0 0 0 0 0 0)) 1 = (word 1804747272 0 0 0 0 0 0 0) := by
  have h : doubledFactor (2058568080 : ZMod AspisCircleGroupOrder.P) 1 = 1804747272 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (8475405079989772799) 1804747272 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (2058568080:ZMod AspisCircleGroupOrder.P) = (word 2058568080 0 0 0 0 0 0 0) from embedded_scalar_word 2058568080,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1804747272:ZMod AspisCircleGroupOrder.P) = (word 1804747272 0 0 0 0 0 0 0) from embedded_scalar_word 1804747272] at hm
  exact hm
theorem SecondEncoder13Twice0 : doubledFactor (word 870985255 0 0 0 0 0 0 0) 2 = (word 2118306204 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder13Double0,SecondEncoder13Double1]
theorem SecondEncoder13Twice2 : doubledFactor (word 2118306204 0 0 0 0 0 0 0) 2 = (word 1245282042 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder13Double2,SecondEncoder13Double3]
theorem SecondEncoder13Twice4 : doubledFactor (word 1245282042 0 0 0 0 0 0 0) 2 = (word 1804747272 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder13Double4,SecondEncoder13Double5]
theorem SecondEncoder13N2_0Even : (word 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200) + (word 1245282042 0 0 0 0 0 0 0) * (word 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909) = (word 1720177696 1637339074 2114846164 1274238824 384033268 398173844 866308075 2089319321) := by
  exact scalar_horner_cells 1245282042 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909 1720177696 1637339074 2114846164 1274238824 384033268 398173844 866308075 2089319321
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (935946361609488285) 1720177696 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1006275995699366499) 1637339074 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1973605667051056649) 2114846164 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (44594131291765544) 1274238824 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1695445757099050006) 384033268 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1323888615398103863) 398173844 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (268964057693533478) 866308075 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2292683674969570378) 2089319321 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_0Odd : (word 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927) + (word 1245282042 0 0 0 0 0 0 0) * (word 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409) = (word 300815133 1668663295 654945150 946011794 1903850126 1511094107 957881108 430403883) := by
  exact scalar_horner_cells 1245282042 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409 300815133 1668663295 654945150 946011794 1903850126 1511094107 957881108 430403883
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1622447496454595663) 300815133 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1164005884316550561) 1668663295 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (870259751372593722) 654945150 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1427861639465626977) 946011794 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (743824043711742593) 1903850126 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2216301415541617297) 1511094107 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2144471628196788201) 957881108 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1372646263120344105) 430403883 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_0Join : (word 1720177696 1637339074 2114846164 1274238824 384033268 398173844 866308075 2089319321) + (word 2058568080 0 0 0 0 0 0 0) * (word 300815133 1668663295 654945150 946011794 1903850126 1511094107 957881108 430403883) = (word 801372102 2017761913 42948014 1885924733 887881824 1507110166 499715567 639407091) := by
  exact scalar_horner_cells 2058568080 1720177696 1637339074 2114846164 1274238824 384033268 398173844 866308075 2089319321 300815133 1668663295 654945150 946011794 1903850126 1511094107 957881108 430403883 801372102 2017761913 42948014 1885924733 887881824 1507110166 499715567 639407091
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (619248432494932336) 801372102 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3435056996991962674) 2017761913 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1348249182055658164) 42948014 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1947429683706174344) 1885924733 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3919205098871611348) 887881824 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3110690094944478404) 1507110166 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1971863474230140715) 499715567 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (886015697141173961) 639407091 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_0 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) (word 1245282042 0 0 0 0 0 0 0) = (word 801372102 2017761913 42948014 1885924733 887881824 1507110166 499715567 639407091) := by
  rw [natural_eval_four (n := 1),SecondEncoder13Double4,SecondEncoder13Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2058568080 0 0 0 0 0 0 0)*b) SecondEncoder13N2_0Even SecondEncoder13N2_0Odd) SecondEncoder13N2_0Join
theorem SecondEncoder13N2_4Even : (word 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626) + (word 1245282042 0 0 0 0 0 0 0) * (word 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860) = (word 380213149 430867545 1414798708 1266649151 30764307 1504786905 1648670578 1966921775) := by
  exact scalar_horner_cells 1245282042 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860 380213149 430867545 1414798708 1266649151 30764307 1504786905 1648670578 1966921775
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1777304000460559992) 380213149 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2053125477281967836) 430867545 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3046786788652898) 1414798708 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1889107299999456790) 1266649151 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2491248366771505841) 30764307 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (782570736420698617) 1504786905 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1160638389419893380) 1648670578 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (259129322425261746) 1966921775 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_4Odd : (word 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811) + (word 1245282042 0 0 0 0 0 0 0) * (word 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635) = (word 22673708 996682734 140404720 1431454303 1353365138 1946214434 1432163338 256642303) := by
  exact scalar_horner_cells 1245282042 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635 22673708 996682734 140404720 1431454303 1353365138 1946214434 1432163338 256642303
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1567596202576808010) 22673708 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2415796392361125860) 996682734 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2304217287997650203) 140404720 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1663704923346627775) 1431454303 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (91305991649489393) 1353365138 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2233682725561277165) 1946214434 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (995271144678178912) 1432163338 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (623410152178873481) 256642303 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_4Join : (word 380213149 430867545 1414798708 1266649151 30764307 1504786905 1648670578 1966921775) + (word 2058568080 0 0 0 0 0 0 0) * (word 22673708 996682734 140404720 1431454303 1353365138 1946214434 1432163338 256642303) = (word 1687786078 1405822003 380123092 752214191 1134616387 772880703 562612752 172478259) := by
  exact scalar_horner_cells 2058568080 380213149 430867545 1414798708 1266649151 30764307 1504786905 1648670578 1966921775 22673708 996682734 140404720 1431454303 1353365138 1946214434 1432163338 256642303 1687786078 1405822003 380123092 752214191 1134616387 772880703 562612752 172478259
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (46675371924253789) 1687786078 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2051739262530398265) 1405822003 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (289032676288136308) 380123092 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2946746137401097391) 752214191 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2785994273702359347) 1134616387 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4006414912172453625) 772880703 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2948205734601721618) 562612752 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (528315654900410015) 172478259 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_4 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) (word 1245282042 0 0 0 0 0 0 0) = (word 1687786078 1405822003 380123092 752214191 1134616387 772880703 562612752 172478259) := by
  rw [natural_eval_four (n := 1),SecondEncoder13Double4,SecondEncoder13Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2058568080 0 0 0 0 0 0 0)*b) SecondEncoder13N2_4Even SecondEncoder13N2_4Odd) SecondEncoder13N2_4Join
theorem SecondEncoder13N2_8Even : (word 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522) + (word 1245282042 0 0 0 0 0 0 0) * (word 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864) = (word 1459499736 311147712 1833568413 1061970877 95716047 2127631998 502943600 1863851165) := by
  exact scalar_horner_cells 1245282042 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864 1459499736 311147712 1833568413 1061970877 95716047 2127631998 502943600 1863851165
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2530439240383355054) 1459499736 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1477533006452833246) 311147712 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (459184410605606154) 1833568413 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (433339624530989966) 1061970877 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1567002026136980154) 95716047 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1406059714500521670) 2127631998 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (148772170008967280) 502943600 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1328311054492099810) 1863851165 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_8Odd : (word 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772) + (word 1245282042 0 0 0 0 0 0 0) * (word 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549) = (word 631194465 947363967 1782548973 651862860 470172655 1221722345 1835666256 2111040104) := by
  exact scalar_horner_cells 1245282042 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549 631194465 947363967 1782548973 651862860 470172655 1221722345 1835666256 2111040104
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (935070487840239634) 631194465 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2561310979449187063) 947363967 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1460272522212126127) 1782548973 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (319073148840410271) 651862860 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1851155250206278694) 470172655 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1400733387214369209) 1221722345 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (137082047756502150) 1835666256 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (367294133236277830) 2111040104 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_8Join : (word 1459499736 311147712 1833568413 1061970877 95716047 2127631998 502943600 1863851165) + (word 2058568080 0 0 0 0 0 0 0) * (word 631194465 947363967 1782548973 651862860 470172655 1221722345 1835666256 2111040104) = (word 1804809886 713317472 463283627 690051017 1635033116 971368039 139610512 1948684630) := by
  exact scalar_horner_cells 2058568080 1459499736 311147712 1833568413 1061970877 95716047 2127631998 502943600 1863851165 631194465 947363967 1782548973 651862860 470172655 1221722345 1835666256 2111040104 1804809886 713317472 463283627 690051017 1635033116 971368039 139610512 1948684630
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1299356779381176936) 1804809886 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1950213222919521072) 713317472 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3669498418688150253) 463283627 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1341904077195479677) 690051017 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (967882419767568447) 1635033116 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2514998624167379598) 971368039 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3778843960637652080) 139610512 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4345719775558131485) 1948684630 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_8 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) (word 1245282042 0 0 0 0 0 0 0) = (word 1804809886 713317472 463283627 690051017 1635033116 971368039 139610512 1948684630) := by
  rw [natural_eval_four (n := 1),SecondEncoder13Double4,SecondEncoder13Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2058568080 0 0 0 0 0 0 0)*b) SecondEncoder13N2_8Even SecondEncoder13N2_8Odd) SecondEncoder13N2_8Join
theorem SecondEncoder13N2_12Even : (word 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325) + (word 1245282042 0 0 0 0 0 0 0) * (word 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738) = (word 706106602 1953490171 1248783013 278468273 1554805074 302757325 1263151808 1448122431) := by
  exact scalar_horner_cells 1245282042 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738 706106602 1953490171 1248783013 278468273 1554805074 302757325 1263151808 1448122431
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (959973565131738924) 706106602 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (982654792590014036) 1953490171 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1487288211702487334) 1248783013 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (165637335969442338) 278468273 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2041416871428967850) 1554805074 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (223559589190646087) 302757325 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2352674435128715490) 1263151808 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2217587972931563321) 1448122431 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_12Odd : (word 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223) + (word 1245282042 0 0 0 0 0 0 0) * (word 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288) = (word 246962605 903966353 544111879 366082560 160397762 137753554 1695317780 485492274) := by
  exact scalar_horner_cells 1245282042 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288 246962605 903966353 544111879 366082560 160397762 137753554 1695317780 485492274
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1305336121768370458) 246962605 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (705966147988176288) 903966353 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (525517531324642869) 544111879 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1068012423395232440) 366082560 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (503757412005843037) 160397762 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2024427020926421125) 137753554 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1719377784323937564) 1695317780 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2408731980252640319) 485492274 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_12Join : (word 706106602 1953490171 1248783013 278468273 1554805074 302757325 1263151808 1448122431) + (word 2058568080 0 0 0 0 0 0 0) * (word 246962605 903966353 544111879 366082560 160397762 137753554 1695317780 485492274) = (word 1956709898 492452296 2001715167 169502666 1260082185 2063735288 309274204 1402606274) := by
  exact scalar_horner_cells 2058568080 706106602 1953490171 1248783013 278468273 1554805074 302757325 1263151808 1448122431 246962605 903966353 544111879 366082560 160397762 137753554 1695317780 485492274 1956709898 492452296 2001715167 169502666 1260082185 2063735288 309274204 1402606274
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (508389336312755002) 1956709898 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1860876281633302411) 492452296 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1120091347307005333) 2001715167 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (753605872939153073) 169502666 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (330189714511442034) 1260082185 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (283575069473713645) 2063735288 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3489927068627614208) 309274204 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (999418899791136351) 1402606274 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_12 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) (word 1245282042 0 0 0 0 0 0 0) = (word 1956709898 492452296 2001715167 169502666 1260082185 2063735288 309274204 1402606274) := by
  rw [natural_eval_four (n := 1),SecondEncoder13Double4,SecondEncoder13Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2058568080 0 0 0 0 0 0 0)*b) SecondEncoder13N2_12Even SecondEncoder13N2_12Odd) SecondEncoder13N2_12Join
theorem SecondEncoder13N1_0Even : (word 801372102 2017761913 42948014 1885924733 887881824 1507110166 499715567 639407091) + (word 2118306204 0 0 0 0 0 0 0) * (word 1687786078 1405822003 380123092 752214191 1134616387 772880703 562612752 172478259) = (word 1958518982 1229481194 937965631 1803496756 104549747 1677001797 218031601 1524100917) := by
  exact scalar_horner_cells 2118306204 801372102 2017761913 42948014 1885924733 887881824 1507110166 499715567 639407091 1687786078 1405822003 380123092 752214191 1134616387 772880703 562612752 172478259 1958518982 1229481194 937965631 1803496756 104549747 1677001797 218031601 1524100917
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3575247720853600014) 1958518982 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2977961472692368525) 1229481194 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (805217104110210782) 937965631 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1593419989418065697) 1803496756 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2403464932630046772) 104549747 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1637197989623891578) 1677001797 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1191786083510828975) 218031601 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (365361766734225927) 1524100917 2147483647).mpr (by norm_num))
theorem SecondEncoder13N1_0Odd : (word 1804809886 713317472 463283627 690051017 1635033116 971368039 139610512 1948684630) + (word 2118306204 0 0 0 0 0 0 0) * (word 1956709898 492452296 2001715167 169502666 1260082185 2063735288 309274204 1402606274) = (word 1494227811 1466022882 487254651 1153528979 2105474485 282571245 1192422843 54500134) := by
  exact scalar_horner_cells 2118306204 1804809886 713317472 463283627 690051017 1635033116 971368039 139610512 1948684630 1956709898 492452296 2001715167 169502666 1260082185 2063735288 309274204 1402606274 1494227811 1466022882 487254651 1153528979 2105474485 282571245 1192422843 54500134
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4144910718166417078) 1494227811 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1043164754504161856) 1466022882 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4240245657360279695) 487254651 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (359058549672390881) 1153528979 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2669239911670408856) 2105474485 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4371623264955494791) 282571245 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (655137465209972128) 1192422843 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2971149573932208526) 54500134 2147483647).mpr (by norm_num))
theorem SecondEncoder13N1_0Join : (word 1958518982 1229481194 937965631 1803496756 104549747 1677001797 218031601 1524100917) + (word 1065610665 0 0 0 0 0 0 0) * (word 1494227811 1466022882 487254651 1153528979 2105474485 282571245 1192422843 54500134) = (word 915674486 1639961050 1334522099 1584942662 215364810 431253587 1300858812 579219657) := by
  exact scalar_horner_cells 1065610665 1958518982 1229481194 937965631 1803496756 104549747 1677001797 218031601 1524100917 1494227811 1466022882 487254651 1153528979 2105474485 282571245 1192422843 54500134 915674486 1639961050 1334522099 1584942662 215364810 431253587 1300858812 579219657
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1592265093299723297) 915674486 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1562209619422717724) 1639961050 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (519223753614418546) 1334522099 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1229212784212457791) 1584942662 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2243616066205932272) 215364810 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (301110933971329722) 431253587 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1270658498908452196) 1300858812 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (58075925558430027) 579219657 2147483647).mpr (by norm_num))
theorem SecondEncoder13N1_0 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) (word 2118306204 0 0 0 0 0 0 0) = (word 915674486 1639961050 1334522099 1584942662 215364810 431253587 1300858812 579219657) := by
  rw [natural_eval_four (n := 4),SecondEncoder13Double2,SecondEncoder13Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+0) = 0+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder13N2_0]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+1) = 4+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder13N2_4]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+2) = 8+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder13N2_8]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+3) = 12+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder13N2_12]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1065610665 0 0 0 0 0 0 0)*b) SecondEncoder13N1_0Even SecondEncoder13N1_0Odd) SecondEncoder13N1_0Join
theorem SecondEncoder13N2_1Even : (word 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410) + (word 1245282042 0 0 0 0 0 0 0) * (word 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958) = (word 212106425 1717433915 755122807 1127865218 656560919 309140686 979774294 743753419) := by
  exact scalar_horner_cells 1245282042 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958 212106425 1717433915 755122807 1127865218 656560919 309140686 979774294 743753419
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1544506316859776025) 212106425 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (838121759862079394) 1717433915 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1426910009813857351) 755122807 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1296973572219752019) 1127865218 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (932167210233946320) 656560919 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1590304964109488365) 309140686 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1018616812614481446) 979774294 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (427660934420762646) 743753419 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_1Odd : (word 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642) + (word 1245282042 0 0 0 0 0 0 0) * (word 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752) = (word 1792956154 2097626479 81263003 1056281381 593991162 925535823 1763756645 393467580) := by
  exact scalar_horner_cells 1245282042 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752 1792956154 2097626479 81263003 1056281381 593991162 925535823 1763756645 393467580
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (730886914916553581) 1792956154 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1715619991139190490) 2097626479 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (404893028664936826) 81263003 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2446509658442961920) 1056281381 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1869549182206059475) 593991162 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1693725966836689081) 925535823 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1168928649222491538) 1763756645 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2149721364008347226) 393467580 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_1Join : (word 212106425 1717433915 755122807 1127865218 656560919 309140686 979774294 743753419) + (word 2058568080 0 0 0 0 0 0 0) * (word 1792956154 2097626479 81263003 1056281381 593991162 925535823 1763756645 393467580) = (word 2030729194 1669378660 652519185 1223835965 37321128 1151207846 1000416195 452103480) := by
  exact scalar_horner_cells 2058568080 212106425 1717433915 755122807 1127865218 656560919 309140686 979774294 743753419 1792956154 2097626479 81263003 1056281381 593991162 925535823 1763756645 393467580 2030729194 1669378660 652519185 1223835965 37321128 1151207846 1000416195 452103480
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3690922307676070745) 2030729194 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4318106915149624235) 1669378660 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (167285424815867047) 652519185 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2174427135552783698) 1223835965 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1222771246551869879) 37321128 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1905278502433470526) 1151207846 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3630813131264665894) 1000416195 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (809979801446599819) 452103480 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_1 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) (word 1245282042 0 0 0 0 0 0 0) = (word 2030729194 1669378660 652519185 1223835965 37321128 1151207846 1000416195 452103480) := by
  rw [natural_eval_four (n := 1),SecondEncoder13Double4,SecondEncoder13Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2058568080 0 0 0 0 0 0 0)*b) SecondEncoder13N2_1Even SecondEncoder13N2_1Odd) SecondEncoder13N2_1Join
theorem SecondEncoder13N2_5Even : (word 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055) + (word 1245282042 0 0 0 0 0 0 0) * (word 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331) = (word 1898971200 2080090016 793596228 276701627 1950392846 414004984 477000676 2058708355) := by
  exact scalar_horner_cells 1245282042 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331 1898971200 2080090016 793596228 276701627 1950392846 414004984 477000676 2058708355
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1700812638075420694) 1898971200 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (631610455599860455) 2080090016 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (914698721540308476) 793596228 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1572602719503916556) 276701627 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1409090707102396670) 1950392846 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (83835169980123055) 414004984 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1933576295355224345) 477000676 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2164897091441057957) 2058708355 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_5Odd : (word 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285) + (word 1245282042 0 0 0 0 0 0 0) * (word 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097) = (word 1972386355 143832801 159543077 2120842415 693577734 122039797 1764632169 840092949) := by
  exact scalar_horner_cells 1245282042 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097 1972386355 143832801 159543077 2120842415 693577734 122039797 1764632169 840092949
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1968720412194611362) 1972386355 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1054941424653100955) 143832801 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1162462136270496982) 159543077 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2074541691285863253) 2120842415 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (239316776611132760) 693577734 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (616333882042277160) 122039797 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1324570846549410324) 1764632169 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2660079468868914359) 840092949 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_5Join : (word 1898971200 2080090016 793596228 276701627 1950392846 414004984 477000676 2058708355) + (word 2058568080 0 0 0 0 0 0 0) * (word 1972386355 143832801 159543077 2120842415 693577734 122039797 1764632169 840092949) = (word 561171283 813465359 148954698 34031175 1447273123 1830443379 1214447866 50995645) := by
  exact scalar_horner_cells 2058568080 1898971200 2080090016 793596228 276701627 1950392846 414004984 477000676 2058708355 1972386355 143832801 159543077 2120842415 693577734 122039797 1764632169 840092949 561171283 813465359 148954698 34031175 1447273123 1830443379 1214447866 50995645
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4060291593729519600) 561171283 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (296089615075682096) 813465359 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (328430286490778388) 148954698 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4365898498505814827) 34031175 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1427776986161523566) 1447273123 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (251227231007884744) 1830443379 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3632615456521566196) 1214447866 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1729388531103176275) 50995645 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_5 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) (word 1245282042 0 0 0 0 0 0 0) = (word 561171283 813465359 148954698 34031175 1447273123 1830443379 1214447866 50995645) := by
  rw [natural_eval_four (n := 1),SecondEncoder13Double4,SecondEncoder13Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2058568080 0 0 0 0 0 0 0)*b) SecondEncoder13N2_5Even SecondEncoder13N2_5Odd) SecondEncoder13N2_5Join
theorem SecondEncoder13N2_9Even : (word 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041) + (word 1245282042 0 0 0 0 0 0 0) * (word 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747) = (word 747934151 119182507 230872917 1936764570 1735211936 1119174222 748719075 1443352004) := by
  exact scalar_horner_cells 1245282042 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747 747934151 119182507 230872917 1936764570 1735211936 1119174222 748719075 1443352004
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1144841604038523656) 747934151 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (622168537126260401) 119182507 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2411367378372070303) 230872917 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (841730402339247084) 1936764570 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1345836511640321350) 1735211936 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (714217574944107547) 1119174222 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1623493559809273422) 748719075 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1957300377098672415) 1443352004 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_9Odd : (word 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742) + (word 1245282042 0 0 0 0 0 0 0) * (word 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285) = (word 2098804003 2102652626 961699448 1573281091 256985673 1106649814 371933954 1897049285) := by
  exact scalar_horner_cells 1245282042 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285 2098804003 2102652626 961699448 1573281091 256985673 1106649814 371933954 1897049285
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2331832924634122690) 2098804003 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2124119435045185556) 2102652626 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (413723087164846223) 961699448 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (324650798300763367) 1573281091 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2465548126671504478) 256985673 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1601710916276145063) 1106649814 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2540147080855973474) 371933954 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2226132533786512712) 1897049285 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_9Join : (word 747934151 119182507 230872917 1936764570 1735211936 1119174222 748719075 1443352004) + (word 2058568080 0 0 0 0 0 0 0) * (word 2098804003 2102652626 961699448 1573281091 256985673 1106649814 371933954 1897049285) = (word 1050972273 1592639485 720321388 242256798 1925020676 1927161312 77596348 1250568265) := by
  exact scalar_horner_cells 2058568080 747934151 119182507 230872917 1936764570 1735211936 1119174222 748719075 1443352004 2098804003 2102652626 961699448 1573281091 256985673 1106649814 371933954 1897049285 1050972273 1592639485 720321388 242256798 1925020676 1927161312 77596348 1250568265
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4320530927499958391) 1050972273 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4328453579330960587) 1592639485 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1979723786437292757) 720321388 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3238706236736939850) 242256798 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (529022505190329776) 1925020676 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2278113983957511342) 1927161312 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (765651366321307395) 77596348 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3905205105731174804) 1250568265 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_9 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) (word 1245282042 0 0 0 0 0 0 0) = (word 1050972273 1592639485 720321388 242256798 1925020676 1927161312 77596348 1250568265) := by
  rw [natural_eval_four (n := 1),SecondEncoder13Double4,SecondEncoder13Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2058568080 0 0 0 0 0 0 0)*b) SecondEncoder13N2_9Even SecondEncoder13N2_9Odd) SecondEncoder13N2_9Join
theorem SecondEncoder13N2_13Even : (word 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509) + (word 1245282042 0 0 0 0 0 0 0) * (word 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963) = (word 2428445 634712393 1292920990 1120530077 1791957354 1654356916 975261766 735667196) := by
  exact scalar_horner_cells 1245282042 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963 2428445 634712393 1292920990 1120530077 1791957354 1654356916 975261766 735667196
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2438491395832842266) 2428445 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2284408658813861412) 634712393 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2074110516543813521) 1292920990 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2359427905983688769) 1120530077 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2361442199071361812) 1791957354 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (825037676661259498) 1654356916 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (403991784359380864) 975261766 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2023329236473922955) 735667196 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_13Odd : (word 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964) + (word 1245282042 0 0 0 0 0 0 0) * (word 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140) = (word 2047276350 1737648872 1696443051 1144328902 1042627933 1382198494 189151657 1511278231) := by
  exact scalar_horner_cells 1245282042 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140 2047276350 1737648872 1696443051 1144328902 1042627933 1382198494 189151657 1511278231
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (473139242741340666) 2047276350 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (704164186703726519) 1737648872 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1477502062598775315) 1696443051 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1387088336173479882) 1144328902 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2549678404226035549) 1042627933 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1476275537736964943) 1382198494 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (297418043540435300) 189151657 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1405454129938164844) 1511278231 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_13Join : (word 2428445 634712393 1292920990 1120530077 1791957354 1654356916 975261766 735667196) + (word 2058568080 0 0 0 0 0 0 0) * (word 2047276350 1737648872 1696443051 1144328902 1042627933 1382198494 189151657 1511278231) = (word 1671906552 1222022525 1788130753 1480384266 1240449312 1110737801 1279222086 622586291) := by
  exact scalar_horner_cells 2058568080 2428445 634712393 1292920990 1120530077 1791957354 1654356916 975261766 735667196 2047276350 1737648872 1696443051 1144328902 1042627933 1382198494 189151657 1511278231 1671906552 1222022525 1788130753 1480384266 1240449312 1110737801 1279222086 622586291
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4214457745051336445) 1671906552 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3577068502781918153) 1222022525 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3492243515619333070) 1788130753 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2355678951799178237) 1480384266 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2146320583982135994) 1240449312 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2845349701626828436) 1110737801 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (389381564354570326) 1279222086 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3111069127071133676) 622586291 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_13 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) (word 1245282042 0 0 0 0 0 0 0) = (word 1671906552 1222022525 1788130753 1480384266 1240449312 1110737801 1279222086 622586291) := by
  rw [natural_eval_four (n := 1),SecondEncoder13Double4,SecondEncoder13Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2058568080 0 0 0 0 0 0 0)*b) SecondEncoder13N2_13Even SecondEncoder13N2_13Odd) SecondEncoder13N2_13Join
theorem SecondEncoder13N1_1Even : (word 2030729194 1669378660 652519185 1223835965 37321128 1151207846 1000416195 452103480) + (word 2118306204 0 0 0 0 0 0 0) * (word 561171283 813465359 148954698 34031175 1447273123 1830443379 1214447866 50995645) = (word 1661402500 47366188 1649029864 1306332065 725624532 103593015 664092706 626397341) := by
  exact scalar_horner_cells 2118306204 2030729194 1669378660 652519185 1223835965 37321128 1151207846 1000416195 452103480 561171283 813465359 148954698 34031175 1447273123 1830443379 1214447866 50995645 1661402500 47366188 1649029864 1306332065 725624532 103593015 664092706 626397341
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1188732612316268926) 1661402500 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1723168718378165896) 47366188 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (315531661540865577) 1649029864 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (72088450355745665) 1306332065 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3065767635370676220) 725624532 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3877439566957631162) 103593015 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2572572449982776859) 664092706 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (108024391632585060) 626397341 2147483647).mpr (by norm_num))
theorem SecondEncoder13N1_1Odd : (word 1050972273 1592639485 720321388 242256798 1925020676 1927161312 77596348 1250568265) + (word 2118306204 0 0 0 0 0 0 0) * (word 1671906552 1222022525 1788130753 1480384266 1240449312 1110737801 1279222086 622586291) = (word 133559980 354630064 589727104 1648706978 312992181 516234035 299986924 1355477825) := by
  exact scalar_horner_cells 2118306204 1050972273 1592639485 720321388 242256798 1925020676 1927161312 77596348 1250568265 1671906552 1222022525 1788130753 1480384266 1240449312 1110737801 1279222086 622586291 133559980 354630064 589727104 1648706978 312992181 516234035 299986924 1355477825
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3541610022660820881) 133559980 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2588617897727884585) 354630064 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3787808468363413000) 589727104 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3135907175214043062) 1648706978 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2627651475282152324) 312992181 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2352882776802778716) 516234035 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2709784081145217892) 299986924 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1318828404001217629) 1355477825 2147483647).mpr (by norm_num))
theorem SecondEncoder13N1_1Join : (word 1661402500 47366188 1649029864 1306332065 725624532 103593015 664092706 626397341) + (word 1065610665 0 0 0 0 0 0 0) * (word 133559980 354630064 589727104 1648706978 312992181 516234035 299986924 1355477825) = (word 1807439099 1929962764 574686414 2142789428 2078905308 1473747488 212402672 2145254647) := by
  exact scalar_horner_cells 1065610665 1661402500 47366188 1649029864 1306332065 725624532 103593015 664092706 626397341 133559980 354630064 589727104 1648706978 312992181 516234035 299986924 1355477825 1807439099 1929962764 574686414 2142789428 2078905308 1473747488 212402672 2145254647
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (142322940766589200) 1807439099 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (377897578375398748) 1929962764 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (628419493110994024) 574686414 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1756879740523052435) 2142789428 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (333527806860834897) 2078905308 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (550104493435576290) 1473747488 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (319669266239037166) 212402672 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1444411627117400966) 2145254647 2147483647).mpr (by norm_num))
theorem SecondEncoder13N1_1 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) (word 2118306204 0 0 0 0 0 0 0) = (word 1807439099 1929962764 574686414 2142789428 2078905308 1473747488 212402672 2145254647) := by
  rw [natural_eval_four (n := 4),SecondEncoder13Double2,SecondEncoder13Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+0) = 1+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder13N2_1]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+1) = 5+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder13N2_5]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+2) = 9+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder13N2_9]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+3) = 13+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder13N2_13]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1065610665 0 0 0 0 0 0 0)*b) SecondEncoder13N1_1Even SecondEncoder13N1_1Odd) SecondEncoder13N1_1Join
theorem SecondEncoder13N2_2Even : (word 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473) + (word 1245282042 0 0 0 0 0 0 0) * (word 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432) = (word 122496391 1238214324 581732809 462665626 699003115 1796368355 1181607242 1247942442) := by
  exact scalar_horner_cells 1245282042 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432 122496391 1238214324 581732809 462665626 699003115 1796368355 1181607242 1247942442
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1508873964576568262) 122496391 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2499403370556445301) 1238214324 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2479070666165169795) 581732809 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2209341042036139944) 462665626 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (219083039665636145) 699003115 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1603252107997257035) 1796368355 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (799011572398724021) 1181607242 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1322094067243289617) 1247942442 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_2Odd : (word 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874) + (word 1245282042 0 0 0 0 0 0 0) * (word 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147) = (word 2076155736 651488254 523672455 1494389323 2126436378 1028067571 1308069445 536783151) := by
  exact scalar_horner_cells 1245282042 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147 2076155736 651488254 523672455 1494389323 2126436378 1028067571 1308069445 536783151
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2153879207564239844) 2076155736 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2460658257409664178) 651488254 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (581614734786296957) 523672455 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2316825928199866491) 1494389323 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (887521971575496459) 2126436378 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1130123659787701757) 1028067571 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (799499487252235565) 1308069445 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1605056660868566048) 536783151 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_2Join : (word 122496391 1238214324 581732809 462665626 699003115 1796368355 1181607242 1247942442) + (word 2058568080 0 0 0 0 0 0 0) * (word 2076155736 651488254 523672455 1494389323 2126436378 1028067571 1308069445 536783151) = (word 464785475 1699821096 1110576976 1258192338 1636794194 1358966912 600413397 1126086751) := by
  exact scalar_horner_cells 2058568080 122496391 1238214324 581732809 462665626 699003115 1796368355 1181607242 1247942442 2076155736 651488254 523672455 1494389323 2126436378 1028067571 1308069445 536783151 464785475 1699821096 1110576976 1258192338 1636794194 1358966912 600413397 1126086751
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4273907927361003271) 464785475 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1341132925417546644) 1699821096 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1078015400819969209) 1110576976 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3076302159883275466) 1258192338 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4377414052600617355) 1636794194 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2116347087540102035) 1358966912 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2692750007081922842) 600413397 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1105004661778362522) 1126086751 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_2 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) (word 1245282042 0 0 0 0 0 0 0) = (word 464785475 1699821096 1110576976 1258192338 1636794194 1358966912 600413397 1126086751) := by
  rw [natural_eval_four (n := 1),SecondEncoder13Double4,SecondEncoder13Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2058568080 0 0 0 0 0 0 0)*b) SecondEncoder13N2_2Even SecondEncoder13N2_2Odd) SecondEncoder13N2_2Join
theorem SecondEncoder13N2_6Even : (word 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071) + (word 1245282042 0 0 0 0 0 0 0) * (word 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243) = (word 539033845 752940585 632075517 2145682353 64848680 770102929 808039176 1720740518) := by
  exact scalar_horner_cells 1245282042 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243 539033845 752940585 632075517 2145682353 64848680 770102929 808039176 1720740518
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1743886401998025234) 539033845 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (526362023035203384) 752940585 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2176972940317319751) 632075517 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (128581493895390034) 2145682353 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (133323395552653648) 64848680 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1468949658656133812) 770102929 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1373871647731728656) 808039176 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1001756234195567277) 1720740518 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_6Odd : (word 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363) + (word 1245282042 0 0 0 0 0 0 0) * (word 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641) = (word 1124739875 103948257 870750055 1239354170 375646039 522076701 2126029988 24508328) := by
  exact scalar_horner_cells 1245282042 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641 1124739875 103948257 870750055 1239354170 375646039 522076701 2126029988 24508328
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2523707587484853703) 1124739875 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1680788229592934374) 103948257 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (804859872285800403) 870750055 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (238452827305851920) 1239354170 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1677791087870245665) 375646039 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2487906758154034709) 522076701 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2646260211022943580) 2126029988 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1918619294639676285) 24508328 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_6Join : (word 539033845 752940585 632075517 2145682353 64848680 770102929 808039176 1720740518) + (word 2058568080 0 0 0 0 0 0 0) * (word 1124739875 103948257 870750055 1239354170 375646039 522076701 2126029988 24508328) = (word 42580818 1835956576 144211273 1938987205 1192775364 131125030 435775316 1756093674) := by
  exact scalar_horner_cells 2058568080 539033845 752940585 632075517 2145682353 64848680 770102929 808039176 1720740518 1124739875 103948257 870750055 1239354170 375646039 522076701 2126029988 24508328 42580818 1835956576 144211273 1938987205 1192775364 131125030 435775316 1756093674
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2315353605517223845) 42580818 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (213984564584777145) 1835956576 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1792498269513319917) 144211273 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2551294936322575953) 1938987205 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (773292945328683800) 1192775364 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1074730432760407009) 131125030 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4376577471227622216) 435775316 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (50452063435710758) 1756093674 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_6 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) (word 1245282042 0 0 0 0 0 0 0) = (word 42580818 1835956576 144211273 1938987205 1192775364 131125030 435775316 1756093674) := by
  rw [natural_eval_four (n := 1),SecondEncoder13Double4,SecondEncoder13Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2058568080 0 0 0 0 0 0 0)*b) SecondEncoder13N2_6Even SecondEncoder13N2_6Odd) SecondEncoder13N2_6Join
theorem SecondEncoder13N2_10Even : (word 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547) + (word 1245282042 0 0 0 0 0 0 0) * (word 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058) = (word 1913224897 241922518 1161852719 627260674 1014757798 503810673 995954140 480378681) := by
  exact scalar_horner_cells 1245282042 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058 1913224897 241922518 1161852719 627260674 1014757798 503810673 995954140 480378681
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1341854503758662562) 1913224897 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2322991569393785033) 241922518 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2014481432475776718) 1161852719 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (235819852828746546) 627260674 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1715646163587011445) 1014757798 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1667069973459258323) 503810673 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (283175666512361555) 995954140 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1798049115645023983) 480378681 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_10Odd : (word 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010) + (word 1245282042 0 0 0 0 0 0 0) * (word 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762) = (word 1975639000 968396716 1920986650 1601415834 1489194369 1179877842 540741217 1205802024) := by
  exact scalar_horner_cells 1245282042 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762 1975639000 968396716 1920986650 1601415834 1489194369 1179877842 540741217 1205802024
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1148497309628189545) 1975639000 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1649988506743517200) 968396716 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1556421745400669041) 1920986650 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1126130766706771628) 1601415834 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2632358820742120628) 1489194369 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1618942080319765333) 1179877842 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (124549486516507695) 540741217 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2526669495796106014) 1205802024 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_10Join : (word 1913224897 241922518 1161852719 627260674 1014757798 503810673 995954140 480378681) + (word 2058568080 0 0 0 0 0 0 0) * (word 1975639000 968396716 1920986650 1601415834 1489194369 1179877842 540741217 1205802024) = (word 13676343 122662192 1989888077 1039284450 1095681963 2117531418 1106522681 454607798) := by
  exact scalar_horner_cells 2058568080 1913224897 241922518 1161852719 627260674 1014757798 503810673 995954140 480378681 1975639000 968396716 1920986650 1601415834 1489194369 1179877842 540741217 1205802024 13676343 122662192 1989888077 1039284450 1095681963 2117531418 1106522681 454607798
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4066987384916344897) 13676343 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1993510568576347798) 122662192 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3954481800957984719) 1989888077 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3296623519306239394) 1039284450 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3065607993953899318) 1095681963 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2428858864344294033) 2117531418 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1113152609852507500) 1106522681 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2482225557886172601) 454607798 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_10 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) (word 1245282042 0 0 0 0 0 0 0) = (word 13676343 122662192 1989888077 1039284450 1095681963 2117531418 1106522681 454607798) := by
  rw [natural_eval_four (n := 1),SecondEncoder13Double4,SecondEncoder13Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2058568080 0 0 0 0 0 0 0)*b) SecondEncoder13N2_10Even SecondEncoder13N2_10Odd) SecondEncoder13N2_10Join
theorem SecondEncoder13N2_14Even : (word 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597) + (word 1245282042 0 0 0 0 0 0 0) * (word 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208) = (word 766622752 1443195644 1628861711 283353314 1283818054 490978465 1340514250 204387441) := by
  exact scalar_horner_cells 1245282042 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208 766622752 1443195644 1628861711 283353314 1283818054 490978465 1340514250 204387441
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1250893194178697897) 766622752 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1273421865975363099) 1443195644 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1949652563099473845) 1628861711 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1784040059563885291) 283353314 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1814631699555272305) 1283818054 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (197408420436447438) 490978465 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2008942155353307980) 1340514250 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1216349418063398333) 204387441 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_14Odd : (word 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824) + (word 1245282042 0 0 0 0 0 0 0) * (word 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825) = (word 1695383746 1228085026 1111395517 2037353532 1757937783 454433936 1709784231 882434367) := by
  exact scalar_horner_cells 1245282042 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825 1695383746 1228085026 1111395517 2037353532 1757937783 454433936 1709784231 882434367
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1064648531177945181) 1695383746 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1171891353633443118) 1228085026 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1273974821207829002) 1111395517 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1746368572469729871) 2037353532 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1320223766263054189) 1757937783 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1196237838822298780) 454433936 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1918463605908028335) 1709784231 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2305111483750421474) 882434367 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_14Join : (word 766622752 1443195644 1628861711 283353314 1283818054 490978465 1340514250 204387441) + (word 2058568080 0 0 0 0 0 0 0) * (word 1695383746 1228085026 1111395517 2037353532 1757937783 454433936 1709784231 882434367) = (word 1333776030 580076826 1068040171 1285169277 1925863940 698048422 1005923048 718718541) := by
  exact scalar_horner_cells 2058568080 766622752 1443195644 1628861711 283353314 1283818054 490978465 1340514250 204387441 1695383746 1228085026 1111395517 2037353532 1757937783 454433936 1709784231 882434367 1333776030 580076826 1068040171 1285169277 1925863940 698048422 1005923048 718718541
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3490062863633050432) 1333776030 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2528096635492765724) 580076826 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2287883337180159071) 1068040171 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4194030948933811874) 1285169277 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3618834607993584694) 1925863940 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (935483195609341345) 698048422 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3519707242964460730) 1005923048 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1816551220805592801) 718718541 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_14 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) (word 1245282042 0 0 0 0 0 0 0) = (word 1333776030 580076826 1068040171 1285169277 1925863940 698048422 1005923048 718718541) := by
  rw [natural_eval_four (n := 1),SecondEncoder13Double4,SecondEncoder13Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2058568080 0 0 0 0 0 0 0)*b) SecondEncoder13N2_14Even SecondEncoder13N2_14Odd) SecondEncoder13N2_14Join
theorem SecondEncoder13N1_2Even : (word 464785475 1699821096 1110576976 1258192338 1636794194 1358966912 600413397 1126086751) + (word 2118306204 0 0 0 0 0 0 0) * (word 42580818 1835956576 144211273 1938987205 1192775364 131125030 435775316 1756093674) = (word 1968865187 1218536823 2093568074 487644897 1457547471 711254412 1596755774 65068010) := by
  exact scalar_horner_cells 2118306204 464785475 1699821096 1110576976 1258192338 1636794194 1358966912 600413397 1126086751 42580818 1835956576 144211273 1938987205 1192775364 131125030 435775316 1756093674 1968865187 1218536823 2093568074 487644897 1457547471 711254412 1596755774 65068010
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (90199211405580347) 1968865187 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3889118206915218600) 1218536823 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (305483635393214668) 2093568074 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4107368627086312158) 487644897 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2526663455176352450) 1457547471 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (277762965907653032) 711254412 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (923105556033273861) 1596755774 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3719944125565440247) 65068010 2147483647).mpr (by norm_num))
theorem SecondEncoder13N1_2Odd : (word 13676343 122662192 1989888077 1039284450 1095681963 2117531418 1106522681 454607798) + (word 2118306204 0 0 0 0 0 0 0) * (word 1333776030 580076826 1068040171 1285169277 1925863940 698048422 1005923048 718718541) = (word 588509185 2032022898 1441288662 556390954 864934876 1557478928 1157570224 130536718) := by
  exact scalar_horner_cells 2118306204 13676343 122662192 1989888077 1039284450 1095681963 2117531418 1106522681 454607798 1333776030 580076826 1068040171 1285169277 1925863940 698048422 1005923048 718718541 588509185 2032022898 1441288662 556390954 864934876 1557478928 1157570224 130536718
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2825346039109166463) 588509185 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1228780339435090696) 2032022898 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2262436122340408961) 1441288662 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2722382053698578958) 556390954 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4079569533257565723) 864934876 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1478680305132541506) 1557478928 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2130853034431512473) 1157570224 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1522465944784736162) 130536718 2147483647).mpr (by norm_num))
theorem SecondEncoder13N1_2Join : (word 1968865187 1218536823 2093568074 487644897 1457547471 711254412 1596755774 65068010) + (word 1065610665 0 0 0 0 0 0 0) * (word 588509185 2032022898 1441288662 556390954 864934876 1557478928 1157570224 130536718) = (word 866112758 1484581844 2081249309 1251839588 1933192745 1038110019 1095593918 588306427) := by
  exact scalar_horner_cells 1065610665 1968865187 1218536823 2093568074 487644897 1457547471 711254412 1596755774 65068010 588509185 2032022898 1441288662 556390954 864934876 1557478928 1157570224 130536718 866112758 1484581844 2081249309 1251839588 1933192745 1038110019 1095593918 588306427
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (627121665955323212) 866112758 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2165345272851543993) 1484581844 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1535852571664348304) 2081249309 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (592896134979569307) 1251839588 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (921683829853600011) 1933192745 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1659666156900821532) 1038110019 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1233519177777594734) 1095593918 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (139101318939965480) 588306427 2147483647).mpr (by norm_num))
theorem SecondEncoder13N1_2 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) (word 2118306204 0 0 0 0 0 0 0) = (word 866112758 1484581844 2081249309 1251839588 1933192745 1038110019 1095593918 588306427) := by
  rw [natural_eval_four (n := 4),SecondEncoder13Double2,SecondEncoder13Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+0) = 2+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder13N2_2]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+1) = 6+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder13N2_6]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+2) = 10+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder13N2_10]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+3) = 14+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder13N2_14]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1065610665 0 0 0 0 0 0 0)*b) SecondEncoder13N1_2Even SecondEncoder13N1_2Odd) SecondEncoder13N1_2Join
theorem SecondEncoder13N2_3Even : (word 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197) + (word 1245282042 0 0 0 0 0 0 0) * (word 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545) = (word 596986730 587042803 740010135 654848946 754867752 1758280367 56793285 174755115) := by
  exact scalar_horner_cells 1245282042 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545 596986730 587042803 740010135 654848946 754867752 1758280367 56793285 174755115
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (941468271087174299) 596986730 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2352105600394254537) 587042803 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2456412602871172120) 740010135 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2578452197921993336) 654848946 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (829454804810513576) 754867752 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1785163828493869209) 1758280367 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1336009998455385277) 56793285 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1205132337851372087) 174755115 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_3Odd : (word 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592) + (word 1245282042 0 0 0 0 0 0 0) * (word 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735) = (word 464716618 2124648122 266569175 1651845375 926131693 749034705 352705484 883212634) := by
  exact scalar_horner_cells 1245282042 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735 464716618 2124648122 266569175 1651845375 926131693 749034705 352705484 883212634
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1535969745345530521) 464716618 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (959266095242645470) 2124648122 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (369078335967662146) 266569175 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (162772980704777900) 1651845375 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2024956485955450761) 926131693 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (223306686930267218) 749034705 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1253658669518296054) 352705484 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2263990914975146462) 883212634 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_3Join : (word 596986730 587042803 740010135 654848946 754867752 1758280367 56793285 174755115) + (word 2058568080 0 0 0 0 0 0 0) * (word 464716618 2124648122 266569175 1651845375 926131693 749034705 352705484 883212634) = (word 1466456243 1336823860 2074256488 1460047739 47081759 760325077 1330122233 1150544754) := by
  exact scalar_horner_cells 2058568080 596986730 587042803 740010135 654848946 754867752 1758280367 56793285 174755115 464716618 2124648122 266569175 1651845375 926131693 749034705 352705484 883212634 1466456243 1336823860 2074256488 1460047739 47081759 760325077 1330122233 1150544754
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (956650796657340170) 1466456243 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4373732805768188563) 1336823860 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (548750795506944135) 2074256488 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3400436162725478946) 1460047739 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1906505141841027192) 47081759 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1541938936283496767) 760325077 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (726068251060144005) 1330122233 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1818153336379877835) 1150544754 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_3 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) (word 1245282042 0 0 0 0 0 0 0) = (word 1466456243 1336823860 2074256488 1460047739 47081759 760325077 1330122233 1150544754) := by
  rw [natural_eval_four (n := 1),SecondEncoder13Double4,SecondEncoder13Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2058568080 0 0 0 0 0 0 0)*b) SecondEncoder13N2_3Even SecondEncoder13N2_3Odd) SecondEncoder13N2_3Join
theorem SecondEncoder13N2_7Even : (word 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856) + (word 1245282042 0 0 0 0 0 0 0) * (word 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086) = (word 1179487112 1852777008 788475853 1964861361 1700633122 459771092 1270186718 1159293924) := by
  exact scalar_horner_cells 1245282042 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086 1179487112 1852777008 788475853 1964861361 1700633122 459771092 1270186718 1159293924
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1684983052210079031) 1179487112 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (911364120729845891) 1852777008 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (83634064953503315) 788475853 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2017183676376314870) 1964861361 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (294221814143584198) 1700633122 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1573462688103361759) 459771092 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1037201151418417399) 1270186718 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (958039168150283468) 1159293924 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_7Odd : (word 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752) + (word 1245282042 0 0 0 0 0 0 0) * (word 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067) = (word 2094343994 1549053228 1643490957 1138931834 543645990 924171645 1539136172 1806025993) := by
  exact scalar_horner_cells 1245282042 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067 2094343994 1549053228 1643490957 1138931834 543645990 924171645 1539136172 1806025993
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1124594635639778689) 2094343994 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1785958766601219354) 1549053228 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2510947787781460770) 1643490957 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (710469883139884874) 1138931834 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1169653043628637864) 543645990 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (920531566429010003) 924171645 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1150417075820242484) 1539136172 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1134980025182142566) 1806025993 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_7Join : (word 1179487112 1852777008 788475853 1964861361 1700633122 459771092 1270186718 1159293924) + (word 2058568080 0 0 0 0 0 0 0) * (word 2094343994 1549053228 1643490957 1138931834 543645990 924171645 1539136172 1806025993) = (word 643912082 1146010036 1191282235 400379898 131125062 1643363677 812852181 1608207030) := by
  exact scalar_horner_cells 2058568080 1179487112 1852777008 788475853 1964861361 1700633122 459771092 1270186718 1159293924 2094343994 1549053228 1643490957 1138931834 543645990 924171645 1539136172 1806025993 643912082 1146010036 1191282235 400379898 131125062 1643363677 812852181 1608207030
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4311349695767598632) 643912082 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3188831531234539248) 1146010036 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3383238024637328413) 1191282235 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2344568720733120081) 400379898 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1119132283534632322) 131125062 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1902470249297862692) 1643363677 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3168416595722776478) 812852181 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3717827461999397364) 1608207030 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_7 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) (word 1245282042 0 0 0 0 0 0 0) = (word 643912082 1146010036 1191282235 400379898 131125062 1643363677 812852181 1608207030) := by
  rw [natural_eval_four (n := 1),SecondEncoder13Double4,SecondEncoder13Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2058568080 0 0 0 0 0 0 0)*b) SecondEncoder13N2_7Even SecondEncoder13N2_7Odd) SecondEncoder13N2_7Join
theorem SecondEncoder13N2_11Even : (word 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563) + (word 1245282042 0 0 0 0 0 0 0) * (word 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138) = (word 1119096205 53127073 1397305133 395350717 595714840 1540032389 54971968 1071405533) := by
  exact scalar_horner_cells 1245282042 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138 1119096205 53127073 1397305133 395350717 595714840 1540032389 54971968 1071405533
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1668631231193134854) 1119096205 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1337225991739479992) 53127073 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (648550778734703663) 1397305133 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2379660014416826979) 395350717 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (745737068080995141) 595714840 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1549254580624878043) 1540032389 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2515520100999951831) 54971968 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2536710673928548359) 1071405533 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_11Odd : (word 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091) + (word 1245282042 0 0 0 0 0 0 0) * (word 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183) = (word 2064128201 1698749413 1931870447 958610827 1785393885 1250461020 1699448448 1862882674) := by
  exact scalar_horner_cells 1245282042 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183 2064128201 1698749413 1931870447 958610827 1785393885 1250461020 1699448448 1862882674
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1734131633002797497) 2064128201 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (576488022481087051) 1698749413 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (451960606427881826) 1931870447 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2100586189258337670) 958610827 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (99374809697802532) 1785393885 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2256703579910155638) 1250461020 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (545267580951669389) 1699448448 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (163645232938651777) 1862882674 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_11Join : (word 1119096205 53127073 1397305133 395350717 595714840 1540032389 54971968 1071405533) + (word 2058568080 0 0 0 0 0 0 0) * (word 2064128201 1698749413 1931870447 958610827 1785393885 1250461020 1699448448 1862882674) = (word 436734869 866786200 979689378 721032994 803116021 1362683769 394448371 284475740) := by
  exact scalar_horner_cells 2058568080 1119096205 53127073 1397305133 395350717 595714840 1540032389 54971968 1071405533 2064128201 1698749413 1931870447 958610827 1785393885 1250461020 1699448448 1862882674 436734869 866786200 979689378 721032994 803116021 1362683769 394448371 284475740
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4249148428725520285) 436734869 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3496991317573664113) 866786200 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3976886838286836893) 979689378 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1973365649999952877) 721032994 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3675354862483905640) 803116021 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2574159142596273989) 1362683769 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3498430328713311808) 394448371 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3834870810552851453) 284475740 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_11 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) (word 1245282042 0 0 0 0 0 0 0) = (word 436734869 866786200 979689378 721032994 803116021 1362683769 394448371 284475740) := by
  rw [natural_eval_four (n := 1),SecondEncoder13Double4,SecondEncoder13Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2058568080 0 0 0 0 0 0 0)*b) SecondEncoder13N2_11Even SecondEncoder13N2_11Odd) SecondEncoder13N2_11Join
theorem SecondEncoder13N2_15Even : (word 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518) + (word 1245282042 0 0 0 0 0 0 0) * (word 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376) = (word 1520908110 679930074 1766241825 1946520524 1425438809 311674287 1389580537 625625249) := by
  exact scalar_horner_cells 1245282042 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376 1520908110 679930074 1766241825 1946520524 1425438809 311674287 1389580537 625625249
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2208498226629895279) 1520908110 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2305207841139158071) 679930074 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2023471519033529569) 1766241825 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1132805897846028768) 1946520524 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2592428065216932139) 1425438809 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1307385055308037663) 311674287 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1823751126406973696) 1389580537 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (117486604012453310) 625625249 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_15Odd : (word 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715) + (word 1245282042 0 0 0 0 0 0 0) * (word 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641) = (word 1029235767 118488135 752459502 1186859990 1729476891 1560621678 71034959 929162106) := by
  exact scalar_horner_cells 1245282042 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641 1029235767 118488135 752459502 1186859990 1729476891 1560621678 71034959 929162106
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (40133266346064443) 1029235767 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2555794256339925403) 118488135 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1958997781842107065) 752459502 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2385349081641328418) 1186859990 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (395893031575272417) 1729476891 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (273181117122617568) 1560621678 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1463543926221491562) 71034959 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1429214734535013637) 929162106 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_15Join : (word 1520908110 679930074 1766241825 1946520524 1425438809 311674287 1389580537 625625249) + (word 2058568080 0 0 0 0 0 0 0) * (word 1029235767 118488135 752459502 1186859990 1729476891 1560621678 71034959 929162106) = (word 1910321278 1929181238 477283530 106938230 65045542 1063471754 63837127 243340116) := by
  exact scalar_horner_cells 2058568080 1520908110 679930074 1766241825 1946520524 1425438809 311674287 1389580537 625625249 1029235767 118488135 752459502 1186859990 1729476891 1560621678 71034959 929162106 1910321278 1929181238 477283530 106938230 65045542 1063471754 63837127 243340116
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2118751898261425470) 1910321278 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (243915893249660874) 1929181238 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1548989114076137985) 477283530 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2443232092789639724) 106938230 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3560245924335678089) 65045542 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3212645971598512527) 1063471754 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (146230300551089257) 63837127 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1912743453182801729) 243340116 2147483647).mpr (by norm_num))
theorem SecondEncoder13N2_15 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) (word 1245282042 0 0 0 0 0 0 0) = (word 1910321278 1929181238 477283530 106938230 65045542 1063471754 63837127 243340116) := by
  rw [natural_eval_four (n := 1),SecondEncoder13Double4,SecondEncoder13Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2058568080 0 0 0 0 0 0 0)*b) SecondEncoder13N2_15Even SecondEncoder13N2_15Odd) SecondEncoder13N2_15Join
theorem SecondEncoder13N1_3Even : (word 1466456243 1336823860 2074256488 1460047739 47081759 760325077 1330122233 1150544754) + (word 2118306204 0 0 0 0 0 0 0) * (word 643912082 1146010036 1191282235 400379898 131125062 1643363677 812852181 1608207030) = (word 759267993 2067722464 1580552223 1739383873 613174730 908072927 2135474105 290994676) := by
  exact scalar_horner_cells 2118306204 1466456243 1336823860 2074256488 1460047739 47081759 760325077 1330122233 1150544754 643912082 1146010036 1191282235 400379898 131125062 1643363677 812852181 1608207030 759267993 2067722464 1580552223 1739383873 613174730 908072927 2135474105 290994676
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1364002959597612971) 759267993 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2427600170441887204) 2067722464 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2523500551189742428) 1580552223 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (848127223350334931) 1739383873 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (277763032381566407) 613174730 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3481147473177677185) 908072927 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1721869819277353157) 2135474105 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3406674930115958874) 290994676 2147483647).mpr (by norm_num))
theorem SecondEncoder13N1_3Odd : (word 436734869 866786200 979689378 721032994 803116021 1362683769 394448371 284475740) + (word 2118306204 0 0 0 0 0 0 0) * (word 1910321278 1929181238 477283530 106938230 65045542 1063471754 63837127 243340116) = (word 481405823 1745667683 1895511661 828112107 504363282 1230732795 1168962031 566238457) := by
  exact scalar_horner_cells 2118306204 436734869 866786200 979689378 721032994 803116021 1362683769 394448371 284475740 1910321278 1929181238 477283530 106938230 65045542 1063471754 63837127 243340116 481405823 1745667683 1895511661 828112107 504363282 1230732795 1168962031 566238457
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4046645415257343581) 481405823 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4086596585962586752) 1745667683 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1011032663645709498) 1895511661 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (226527916774811914) 828112107 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (137786375964258589) 504363282 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2252758815639645585) 1230732795 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (135226582564084279) 1168962031 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (515468877689355404) 566238457 2147483647).mpr (by norm_num))
theorem SecondEncoder13N1_3Join : (word 759267993 2067722464 1580552223 1739383873 613174730 908072927 2135474105 290994676) + (word 1065610665 0 0 0 0 0 0 0) * (word 481405823 1745667683 1895511661 828112107 504363282 1230732795 1168962031 566238457) = (word 730485237 346167077 1782988478 4952235 936263021 939476331 1531881714 1596471007) := by
  exact scalar_horner_cells 1065610665 759267993 2067722464 1580552223 1739383873 613174730 908072927 2135474105 290994676 481405823 1745667683 1895511661 828112107 504363282 1230732795 1168962031 566238457 730485237 346167077 1782988478 4952235 936263021 939476331 1531881714 1596471007
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (512991179941170288) 730485237 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1860202102618361659) 346167077 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2019877443174016788) 1782988478 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (882445094774205028) 4952235 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (537454892946777260) 936263021 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1311481993025331602) 939476331 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1245658409349134720) 1531881714 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (603389739003338581) 1596471007 2147483647).mpr (by norm_num))
theorem SecondEncoder13N1_3 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) (word 2118306204 0 0 0 0 0 0 0) = (word 730485237 346167077 1782988478 4952235 936263021 939476331 1531881714 1596471007) := by
  rw [natural_eval_four (n := 4),SecondEncoder13Double2,SecondEncoder13Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+0) = 3+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder13N2_3]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+1) = 7+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder13N2_7]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+2) = 11+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder13N2_11]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+3) = 15+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder13N2_15]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1065610665 0 0 0 0 0 0 0)*b) SecondEncoder13N1_3Even SecondEncoder13N1_3Odd) SecondEncoder13N1_3Join
theorem SecondEncoder13N0_0Even : (word 915674486 1639961050 1334522099 1584942662 215364810 431253587 1300858812 579219657) + (word 870985255 0 0 0 0 0 0 0) * (word 1807439099 1929962764 574686414 2142789428 2078905308 1473747488 212402672 2145254647) = (word 595779295 1893916590 847283062 167725117 324470760 505364590 874804122 594444066) := by
  exact scalar_horner_cells 870985255 915674486 1639961050 1334522099 1584942662 215364810 431253587 1300858812 579219657 1807439099 1929962764 574686414 2142789428 2078905308 1473747488 212402672 2145254647 595779295 1893916590 847283062 167725117 324470760 505364590 874804122 594444066
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1574252805455159731) 595779295 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1680969111783005870) 1893916590 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (500543394177347669) 847283062 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1866337997942826802) 167725117 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1810695870024598350) 324470760 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1283612332072543027) 505364590 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (184999596735460172) 874804122 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1868485166336449642) 594444066 2147483647).mpr (by norm_num))
theorem SecondEncoder13N0_0Odd : (word 866112758 1484581844 2081249309 1251839588 1933192745 1038110019 1095593918 588306427) + (word 870985255 0 0 0 0 0 0 0) * (word 730485237 346167077 1782988478 4952235 936263021 939476331 1531881714 1596471007) = (word 2064063617 747072883 718108364 931919957 1978885477 2143372052 350293158 393962405) := by
  exact scalar_horner_cells 870985255 866112758 1484581844 2081249309 1251839588 1933192745 1038110019 1095593918 588306427 730485237 346167077 1782988478 4952235 936263021 939476331 1531881714 1596471007 2064063617 747072883 718108364 931919957 1978885477 2143372052 350293158 393962405
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (636241871288293193) 2064063617 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (301506421318031479) 747072883 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1552956676254141199) 718108364 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4313324916134513) 931919957 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (815471288025948100) 1978885477 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (818270032760609424) 2143372052 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1334246386393720988) 350293158 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1390502707720308212) 393962405 2147483647).mpr (by norm_num))
theorem SecondEncoder13N0_0Join : (word 595779295 1893916590 847283062 167725117 324470760 505364590 874804122 594444066) + (word 223913553 0 0 0 0 0 0 0) * (word 2064063617 747072883 718108364 931919957 1978885477 2143372052 350293158 393962405) = (word 325744468 1407298342 790750450 340961474 1092486081 2079755631 113928515 943771597) := by
  exact scalar_horner_cells 223913553 595779295 1893916590 847283062 167725117 324470760 505364590 874804122 594444066 2064063617 747072883 718108364 931919957 1978885477 2143372052 350293158 393962405 325744468 1407298342 790750450 340961474 1092486081 2079755631 113928515 943771597
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (462171818696280496) 325744468 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (167279745476399889) 1407298342 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (160794196069540354) 790750450 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (208669508851202338) 340961474 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (443099278459640541) 1092486081 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (479930052069585346) 2079755631 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (78435386474174496) 113928515 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (88213522446419031) 943771597 2147483647).mpr (by norm_num))
theorem SecondEncoder13N0_0 : naturalEval (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) (word 870985255 0 0 0 0 0 0 0) = (word 325744468 1407298342 790750450 340961474 1092486081 2079755631 113928515 943771597) := by
  rw [natural_eval_four (n := 16),SecondEncoder13Double0,SecondEncoder13Twice0]
  have hl0 : laneCoefficients 16 0 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+0) = 0+4*j.val
    omega
  rw [hl0]
  rw [SecondEncoder13N1_0]
  have hl1 : laneCoefficients 16 1 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+1) = 1+4*j.val
    omega
  rw [hl1]
  rw [SecondEncoder13N1_1]
  have hl2 : laneCoefficients 16 2 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+2) = 2+4*j.val
    omega
  rw [hl2]
  rw [SecondEncoder13N1_2]
  have hl3 : laneCoefficients 16 3 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+3) = 3+4*j.val
    omega
  rw [hl3]
  rw [SecondEncoder13N1_3]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 223913553 0 0 0 0 0 0 0)*b) SecondEncoder13N0_0Even SecondEncoder13N0_0Odd) SecondEncoder13N0_0Join
theorem SecondEncoder13Actual : ConcreteProjection.secondEncoder FinalMessageValues
    (parentIndex (pinnedQueries ⟨13,by omega⟩)) = Second13Value := by
  unfold ConcreteProjection.secondEncoder
  change naturalEval FinalMessageValues (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine16X ⟨54177,by omega⟩)) = _
  rw [SecondEncoder13X]
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (870985255:ZMod AspisCircleGroupOrder.P) = (word 870985255 0 0 0 0 0 0 0) from embedded_scalar_word 870985255,Second13Value]
  simpa only [Nat.one_mul,Nat.zero_add] using SecondEncoder13N0_0
#print axioms SecondEncoder13X
#print axioms SecondEncoder13Actual
end AspisRefine.PinnedArithmetic
