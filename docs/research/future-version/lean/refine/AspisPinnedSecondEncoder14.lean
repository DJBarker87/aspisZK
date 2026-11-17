import AspisPinnedSecondEncoder13
import AspisPinnedNaturalEvalCells
import AspisPinnedScalarHornerCells
import R1NaturalEmbedding
import AspisPinnedFinalCoordinates
import AspisPinnedSecondValue14
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 AspisCircleTensorBinding AspisCircleGroupOrder
open AspisRefine.Pinned
attribute [local irreducible] naturalEval FinalMessageValues word
theorem CirclePower63283200 : (g^(63283200:Nat)).val = (1988253811,268366804) := by
  exact circle_power_even 31641600 1880838894 634935479 1988253811 268366804 CirclePower31641600 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3134411882690183795) 1988253811 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2388422688167440452) 268366804 2147483647).mpr (by norm_num))
theorem SecondEncoder14X : AspisV5FriReleasedLineGeometry.storedLine16X ⟨53728,by omega⟩ = (1988253811:ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine16X AspisV5FriReleasedLineGeometry.storedLine16Point AspisV5FriReleasedLineGeometry.line16Point
  change AspisCircleGroupOrder.X (g^(63283200:Int)) = _
  exact circle_nat_coordinate 63283200 1988253811 268366804 CirclePower63283200
theorem SecondEncoder14Double0 : doubledFactor ((word 1988253811 0 0 0 0 0 0 0)) 1 = (word 1244149490 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1988253811 : ZMod AspisCircleGroupOrder.P) 1 = 1244149490 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7906306433912047441) 1244149490 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1988253811:ZMod AspisCircleGroupOrder.P) = (word 1988253811 0 0 0 0 0 0 0) from embedded_scalar_word 1988253811,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1244149490:ZMod AspisCircleGroupOrder.P) = (word 1244149490 0 0 0 0 0 0 0) from embedded_scalar_word 1244149490] at hm
  exact hm
theorem SecondEncoder14Double1 : doubledFactor ((word 1244149490 0 0 0 0 0 0 0)) 1 = (word 348328412 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1244149490 : ZMod AspisCircleGroupOrder.P) 1 = 348328412 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3095815906934520199) 348328412 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1244149490:ZMod AspisCircleGroupOrder.P) = (word 1244149490 0 0 0 0 0 0 0) from embedded_scalar_word 1244149490,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (348328412:ZMod AspisCircleGroupOrder.P) = (word 348328412 0 0 0 0 0 0 0) from embedded_scalar_word 348328412] at hm
  exact hm
theorem SecondEncoder14Double2 : doubledFactor ((word 348328412 0 0 0 0 0 0 0)) 1 = (word 864692185 0 0 0 0 0 0 0) := by
  have h : doubledFactor (348328412 : ZMod AspisCircleGroupOrder.P) 1 = 864692185 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (242665365212883487) 864692185 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (348328412:ZMod AspisCircleGroupOrder.P) = (word 348328412 0 0 0 0 0 0 0) from embedded_scalar_word 348328412,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (864692185:ZMod AspisCircleGroupOrder.P) = (word 864692185 0 0 0 0 0 0 0) from embedded_scalar_word 864692185] at hm
  exact hm
theorem SecondEncoder14Double3 : doubledFactor ((word 864692185 0 0 0 0 0 0 0)) 1 = (word 231802271 0 0 0 0 0 0 0) := by
  have h : doubledFactor (864692185 : ZMod AspisCircleGroupOrder.P) 1 = 231802271 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1495385149600148449) 231802271 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (864692185:ZMod AspisCircleGroupOrder.P) = (word 864692185 0 0 0 0 0 0 0) from embedded_scalar_word 864692185,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (231802271:ZMod AspisCircleGroupOrder.P) = (word 231802271 0 0 0 0 0 0 0) from embedded_scalar_word 231802271] at hm
  exact hm
theorem SecondEncoder14Double4 : doubledFactor ((word 231802271 0 0 0 0 0 0 0)) 1 = (word 712427122 0 0 0 0 0 0 0) := by
  have h : doubledFactor (231802271 : ZMod AspisCircleGroupOrder.P) 1 = 712427122 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (107464585681514881) 712427122 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (231802271:ZMod AspisCircleGroupOrder.P) = (word 231802271 0 0 0 0 0 0 0) from embedded_scalar_word 231802271,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (712427122:ZMod AspisCircleGroupOrder.P) = (word 712427122 0 0 0 0 0 0 0) from embedded_scalar_word 712427122] at hm
  exact hm
theorem SecondEncoder14Double5 : doubledFactor ((word 712427122 0 0 0 0 0 0 0)) 1 = (word 33937003 0 0 0 0 0 0 0) := by
  have h : doubledFactor (712427122 : ZMod AspisCircleGroupOrder.P) 1 = 33937003 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1015104808322405767) 33937003 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (712427122:ZMod AspisCircleGroupOrder.P) = (word 712427122 0 0 0 0 0 0 0) from embedded_scalar_word 712427122,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (33937003:ZMod AspisCircleGroupOrder.P) = (word 33937003 0 0 0 0 0 0 0) from embedded_scalar_word 33937003] at hm
  exact hm
theorem SecondEncoder14Twice0 : doubledFactor (word 1988253811 0 0 0 0 0 0 0) 2 = (word 348328412 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder14Double0,SecondEncoder14Double1]
theorem SecondEncoder14Twice2 : doubledFactor (word 348328412 0 0 0 0 0 0 0) 2 = (word 231802271 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder14Double2,SecondEncoder14Double3]
theorem SecondEncoder14Twice4 : doubledFactor (word 231802271 0 0 0 0 0 0 0) 2 = (word 33937003 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder14Double4,SecondEncoder14Double5]
theorem SecondEncoder14N2_0Even : (word 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200) + (word 231802271 0 0 0 0 0 0 0) * (word 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909) = (word 2105117285 559634257 1649816997 697059048 1133465255 1990255364 1422275764 1432405090) := by
  exact scalar_horner_cells 231802271 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909 2105117285 559634257 1649816997 697059048 1133465255 1990255364 1422275764 1432405090
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (174221169235566576) 2105117285 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (187312636024088478) 559634257 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (367375631926942020) 1649816997 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (8300948410682258) 697059048 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (315597724064733629) 1133465255 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (246434444952067424) 1990255364 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (50066151700592360) 1422275764 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (426770214727213539) 1432405090 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_0Odd : (word 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927) + (word 231802271 0 0 0 0 0 0 0) * (word 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409) = (word 1600120772 1844754102 1150680888 1417274015 1338023613 1574904596 1268757892 282331431) := by
  exact scalar_horner_cells 231802271 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409 1600120772 1844754102 1150680888 1417274015 1338023613 1574904596 1268757892 282331431
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (302009506722611117) 1600120772 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (216673171169945731) 1844754102 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (161993974068213222) 1150680888 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (265788441031694404) 1417274015 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (138458676618383328) 1338023613 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (412552084272695094) 1574904596 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (399181371891473109) 1268757892 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (255510407068550766) 282331431 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_0Join : (word 2105117285 559634257 1649816997 697059048 1133465255 1990255364 1422275764 1432405090) + (word 712427122 0 0 0 0 0 0 0) * (word 1600120772 1844754102 1150680888 1417274015 1338023613 1574904596 1268757892 282331431) = (word 1064062977 369347682 1528301808 879398247 162488863 1803308204 1949808005 1987064400) := by
  exact scalar_horner_cells 712427122 2105117285 559634257 1649816997 697059048 1133465255 1990255364 1422275764 1432405090 1600120772 1844754102 1150680888 1417274015 1338023613 1574904596 1268757892 282331431 1064062977 369347682 1528301808 879398247 162488863 1803308204 1949808005 1987064400
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1139969438553495469) 1064062977 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1314252856245188701) 369347682 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (819776275028061333) 1528301808 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1009704448288893878) 879398247 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (953244312911097041) 162488863 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1122004750743108076) 1803308204 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (903897534934622588) 1949808005 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (201140570269876672) 1987064400 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_0 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) (word 231802271 0 0 0 0 0 0 0) = (word 1064062977 369347682 1528301808 879398247 162488863 1803308204 1949808005 1987064400) := by
  rw [natural_eval_four (n := 1),SecondEncoder14Double4,SecondEncoder14Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 712427122 0 0 0 0 0 0 0)*b) SecondEncoder14N2_0Even SecondEncoder14N2_0Odd) SecondEncoder14N2_0Join
theorem SecondEncoder14N2_4Even : (word 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626) + (word 231802271 0 0 0 0 0 0 0) * (word 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860) = (word 727842675 97200068 1490460613 884007937 1789383694 167871503 710935728 235954062) := by
  exact scalar_horner_cells 231802271 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860 727842675 97200068 1490460613 884007937 1789383694 167871503 710935728 235954062
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (330835176696530373) 727842675 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (382177799213915750) 97200068 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (567143331698725) 1490460613 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (351646735081032274) 884007937 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (463731917637341341) 1789383694 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (145671156042986949) 167871503 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (216046330296986292) 710935728 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (48235472244810686) 235954062 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_4Odd : (word 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811) + (word 231802271 0 0 0 0 0 0 0) * (word 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635) = (word 429090235 6639401 1145611144 725613606 1898892704 234172206 549323867 2123132916) := by
  exact scalar_horner_cells 231802271 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635 429090235 6639401 1145611144 725613606 1898892704 234172206 549323867 2123132916
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (291799245159795199) 429090235 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (449686956191389530) 6639401 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (428917131151736785) 1145611144 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (309689345456439939) 725613606 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (16996100161800679) 1898892704 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (415787518301754903) 234172206 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (185264144920453847) 549323867 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (116044306100511896) 2123132916 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_4Join : (word 727842675 97200068 1490460613 884007937 1789383694 167871503 710935728 235954062) + (word 712427122 0 0 0 0 0 0 0) * (word 429090235 6639401 1145611144 725613606 1898892704 234172206 549323867 2123132916) = (word 711067555 1160362497 922866898 2014425523 836077414 864256433 824906387 1403286683) := by
  exact scalar_horner_cells 712427122 727842675 97200068 1490460613 884007937 1789383694 167871503 710935728 235954062 429090235 6639401 1145611144 725613606 1898892704 234172206 549323867 2123132916 711067555 1160362497 922866898 2014425523 836077414 864256433 824906387 1403286683
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (305695521927196345) 711067555 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4730089443433990) 1160362497 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (816164451741508181) 922866898 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (516946813890629869) 2014425523 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1352822665886901582) 836077414 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (166830630940842635) 864256433 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (391353222323656502) 824906387 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1512577473205301814) 1403286683 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_4 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) (word 231802271 0 0 0 0 0 0 0) = (word 711067555 1160362497 922866898 2014425523 836077414 864256433 824906387 1403286683) := by
  rw [natural_eval_four (n := 1),SecondEncoder14Double4,SecondEncoder14Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 712427122 0 0 0 0 0 0 0)*b) SecondEncoder14N2_4Even SecondEncoder14N2_4Odd) SecondEncoder14N2_4Join
theorem SecondEncoder14N2_8Even : (word 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522) + (word 231802271 0 0 0 0 0 0 0) * (word 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864) = (word 2141233865 1420897438 805707961 681114550 617908073 1166689740 760730317 398354273) := by
  exact scalar_horner_cells 231802271 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864 2141233865 1420897438 805707961 681114550 617908073 1166689740 760730317 398354273
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (471027078851840390) 2141233865 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (275034487712051149) 1420897438 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (85474604485102419) 805707961 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (80663742775022904) 681114550 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (291688643498341596) 617908073 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (261730134774944117) 1166689740 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (27693105911369046) 760730317 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (247257657593923666) 398354273 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_8Odd : (word 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772) + (word 231802271 0 0 0 0 0 0 0) * (word 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549) = (word 1479204684 1915053353 895123082 406646235 1544422782 2054473470 750872982 1379275030) := by
  exact scalar_horner_cells 231802271 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549 1479204684 1915053353 895123082 406646235 1544422782 2054473470 750872982 1379275030
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (174058129503690088) 1479204684 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (476773680440522468) 1915053353 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (271821544560203272) 895123082 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (59393679333714274) 406646235 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (344582173820296748) 1544422782 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (260738668232711711) 2054473470 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (25517056427039317) 750872982 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (68369745338975551) 1379275030 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_8Join : (word 2141233865 1420897438 805707961 681114550 617908073 1166689740 760730317 398354273) + (word 712427122 0 0 0 0 0 0 0) * (word 1479204684 1915053353 895123082 406646235 1544422782 2054473470 750872982 1379275030) = (word 1840561181 375005059 2038458838 749651207 1307603703 757549493 153082351 477302293) := by
  exact scalar_horner_cells 712427122 2141233865 1420897438 805707961 681114550 617908073 1166689740 760730317 398354273 1479204684 1915053353 895123082 406646235 1544422782 2054473470 750872982 1379275030 1840561181 375005059 2038458838 749651207 1307603703 757549493 153082351 477302293
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1053825538012273313) 1840561181 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1364335950175137504) 375005059 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (637709961950737965) 2038458838 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (289705807554300220) 749651207 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1100288678349401477) 1307603703 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1463662622624143080) 757549493 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (534942278314548121) 153082351 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (982632940467717933) 477302293 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_8 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) (word 231802271 0 0 0 0 0 0 0) = (word 1840561181 375005059 2038458838 749651207 1307603703 757549493 153082351 477302293) := by
  rw [natural_eval_four (n := 1),SecondEncoder14Double4,SecondEncoder14Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 712427122 0 0 0 0 0 0 0)*b) SecondEncoder14N2_8Even SecondEncoder14N2_8Odd) SecondEncoder14N2_8Join
theorem SecondEncoder14N2_12Even : (word 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325) + (word 231802271 0 0 0 0 0 0 0) * (word 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738) = (word 1167720028 1842205565 2092434953 2008667853 2103859076 1416403666 197044988 30527385) := by
  exact scalar_horner_cells 231802271 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738 1167720028 1842205565 2092434953 2008667853 2103859076 1416403666 197044988 30527385
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (178693698130037867) 1167720028 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (182915681719296462) 1842205565 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (276850364048269865) 2092434953 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (30832461963248354) 2008667853 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (379998307182332576) 2103859076 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (41614364729731772) 1416403666 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (437937158521024495) 197044988 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (412791570104631323) 30527385 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_12Odd : (word 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223) + (word 231802271 0 0 0 0 0 0 0) * (word 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288) = (word 502492903 1127997667 2126961978 1240450751 378550333 979178024 897690197 731032357) := by
  exact scalar_horner_cells 231802271 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288 502492903 1127997667 2126961978 1240450751 378550333 979178024 897690197 731032357
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (242981001997120265) 502492903 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (131411642248733825) 1127997667 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (97822142855367626) 2126961978 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (198804526074638188) 1240450751 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (93771619729010344) 378550333 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (376835741250452976) 979178024 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (320052536920739369) 897690197 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (448371956041960271) 731032357 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_12Join : (word 1167720028 1842205565 2092434953 2008667853 2103859076 1416403666 197044988 30527385) + (word 712427122 0 0 0 0 0 0 0) * (word 502492903 1127997667 2126961978 1240450751 378550333 979178024 897690197 731032357) = (word 1915860599 727159758 1730955861 1657363134 179884818 1337348832 807957815 1560490750) := by
  exact scalar_horner_cells 712427122 1167720028 1842205565 2092434953 2008667853 2103859076 1416403666 197044988 30527385 502492903 1127997667 2126961978 1240450751 378550333 979178024 897690197 731032357 1915860599 727159758 1730955861 1657363134 179884818 1337348832 807957815 1560490750
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (357989573877435194) 1915860599 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (803616133365729939) 727159758 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1515305402682402269) 1730955861 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (883730760526336475) 1657363134 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (269689526375190702) 179884818 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (697592982980370594) 1337348832 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (639538843693368022) 807957815 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (520807278216913939) 1560490750 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_12 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) (word 231802271 0 0 0 0 0 0 0) = (word 1915860599 727159758 1730955861 1657363134 179884818 1337348832 807957815 1560490750) := by
  rw [natural_eval_four (n := 1),SecondEncoder14Double4,SecondEncoder14Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 712427122 0 0 0 0 0 0 0)*b) SecondEncoder14N2_12Even SecondEncoder14N2_12Odd) SecondEncoder14N2_12Join
theorem SecondEncoder14N1_0Even : (word 1064062977 369347682 1528301808 879398247 162488863 1803308204 1949808005 1987064400) + (word 348328412 0 0 0 0 0 0 0) * (word 711067555 1160362497 922866898 2014425523 836077414 864256433 824906387 1403286683) = (word 1110809480 422879878 1286536480 2067719604 771019567 306876308 996808763 1059380466) := by
  exact scalar_horner_cells 348328412 1064062977 369347682 1528301808 879398247 162488863 1803308204 1949808005 1987064400 711067555 1160362497 922866898 2014425523 836077414 864256433 824906387 1403286683 1110809480 422879878 1286536480 2067719604 771019567 306876308 996808763 1059380466
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (247685033321935637) 1110809480 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (404187226293712446) 422879878 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (321460762596007784) 1286536480 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (701681644398257723) 2067719604 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (291229518090175431) 771019567 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (301045072670982600) 306876308 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (287338333782175449) 996808763 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (488804623857201796) 1059380466 2147483647).mpr (by norm_num))
theorem SecondEncoder14N1_0Odd : (word 1840561181 375005059 2038458838 749651207 1307603703 757549493 153082351 477302293) + (word 348328412 0 0 0 0 0 0 0) * (word 1915860599 727159758 1730955861 1657363134 179884818 1337348832 807957815 1560490750) = (word 951467407 1532989210 1744508766 2004836613 2067611770 1994742281 945943262 2489903) := by
  exact scalar_horner_cells 348328412 1840561181 375005059 2038458838 749651207 1307603703 757549493 153082351 477302293 1915860599 727159758 1730955861 1657363134 179884818 1337348832 807957815 1560490750 951467407 1532989210 1744508766 2004836613 2067611770 1994742281 945943262 2489903
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (667348681903599969) 951467407 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (253290404149449355) 1532989210 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (602941108342681570) 1744508766 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (577306669323214415) 2004836613 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (62658994304452719) 2067611770 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (465836595698164277) 1994742281 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (281434662815022131) 945943262 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (543563265365491293) 2489903 2147483647).mpr (by norm_num))
theorem SecondEncoder14N1_0Join : (word 1110809480 422879878 1286536480 2067719604 771019567 306876308 996808763 1059380466) + (word 864692185 0 0 0 0 0 0 0) * (word 951467407 1532989210 1744508766 2004836613 2067611770 1994742281 945943262 2489903) = (word 1526490472 315660301 765420594 701473058 991329457 1327822429 785427029 192399378) := by
  exact scalar_horner_cells 864692185 1110809480 422879878 1286536480 2067719604 771019567 306876308 996808763 1059380466 951467407 1532989210 1744508766 2004836613 2067611770 1994742281 945943262 2489903 1526490472 315660301 765420594 701473058 991329457 1327822429 785427029 192399378
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (822726432225923775) 1526490472 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1325563789999203728) 315660301 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1508463097910730190) 765420594 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1733566553530689009) 701473058 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1787847739904037017) 991329457 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1724838061776650293) 1327822429 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (817949747101616233) 785427029 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2153000724888521) 192399378 2147483647).mpr (by norm_num))
theorem SecondEncoder14N1_0 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) (word 348328412 0 0 0 0 0 0 0) = (word 1526490472 315660301 765420594 701473058 991329457 1327822429 785427029 192399378) := by
  rw [natural_eval_four (n := 4),SecondEncoder14Double2,SecondEncoder14Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+0) = 0+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder14N2_0]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+1) = 4+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder14N2_4]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+2) = 8+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder14N2_8]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+3) = 12+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder14N2_12]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 864692185 0 0 0 0 0 0 0)*b) SecondEncoder14N1_0Even SecondEncoder14N1_0Odd) SecondEncoder14N1_0Join
theorem SecondEncoder14N2_1Even : (word 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410) + (word 231802271 0 0 0 0 0 0 0) * (word 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958) = (word 277601616 226129918 1462339302 995564666 1065724935 1096778816 1181178122 412892484) := by
  exact scalar_horner_cells 231802271 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958 277601616 226129918 1462339302 995564666 1065724935 1096778816 1181178122 412892484
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (287501193927789488) 277601616 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (156011667818672236) 226129918 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (265611299445685955) 1462339302 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (241424360313958432) 995564666 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (173517701945540907) 1065724935 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (296026354785722227) 1096778816 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (189609810640246478) 1181178122 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (79606686631238028) 412892484 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_1Odd : (word 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642) + (word 231802271 0 0 0 0 0 0 0) * (word 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752) = (word 867333337 985833825 892440252 1201499468 1783238646 1723670609 118562107 123628514) := by
  exact scalar_horner_cells 231802271 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752 867333337 985833825 892440252 1201499468 1783238646 1723670609 118562107 123628514
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (136050503018332781) 867333337 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (319353043602996628) 985833825 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (75368568003889180) 892440252 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (455404059218253348) 1201499468 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (348006100511052942) 1783238646 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (315277594972713399) 1723670609 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (217589515748314165) 118562107 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (400158581032427434) 123628514 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_1Join : (word 277601616 226129918 1462339302 995564666 1065724935 1096778816 1181178122 412892484) + (word 712427122 0 0 0 0 0 0 0) * (word 867333337 985833825 892440252 1201499468 1783238646 1723670609 118562107 123628514) = (word 596656883 556514986 267263388 1388620887 931133920 436335247 1378626467 951510470) := by
  exact scalar_horner_cells 712427122 277601616 226129918 1462339302 995564666 1065724935 1096778816 1181178122 412892484 867333337 985833825 892440252 1201499468 1783238646 1723670609 118562107 123628514 596656883 556514986 267263388 1388620887 931133920 436335247 1378626467 951510470
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (617911793371167730) 596656883 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (702334754941131568) 556514986 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (635798641751654046) 267263388 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (855980809067335762) 1388620887 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1270427577474681747) 931133920 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1227989692342636114) 436335247 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (84466861849444176) 1378626467 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (88076306839049192) 951510470 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_1 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) (word 231802271 0 0 0 0 0 0 0) = (word 596656883 556514986 267263388 1388620887 931133920 436335247 1378626467 951510470) := by
  rw [natural_eval_four (n := 1),SecondEncoder14Double4,SecondEncoder14Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 712427122 0 0 0 0 0 0 0)*b) SecondEncoder14N2_1Even SecondEncoder14N2_1Odd) SecondEncoder14N2_1Join
theorem SecondEncoder14N2_5Even : (word 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055) + (word 231802271 0 0 0 0 0 0 0) * (word 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331) = (word 1682662037 830841268 797244478 558273631 1325941020 1847425397 2075940358 1110954391) := by
  exact scalar_horner_cells 231802271 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331 1682662037 830841268 797244478 558273631 1325941020 1847425397 2075940358 1110954391
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (316596738301482105) 1682662037 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (117570746921926083) 830841268 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (170266039920831519) 797244478 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (292731180177332597) 558273631 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (262294336870320766) 1325941020 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (15605447682594641) 1847425397 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (359924388083985249) 2075940358 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (402983457170944756) 1110954391 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_5Odd : (word 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285) + (word 231802271 0 0 0 0 0 0 0) * (word 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097) = (word 1771022576 1325399832 442546854 538658478 811256361 639500023 481627294 373824238) := by
  exact scalar_horner_cells 231802271 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097 1771022576 1325399832 442546854 538658478 811256361 639500023 481627294 373824238
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (366466269360407214) 1771022576 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (196371433629987210) 1325399832 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (216385810685966119) 442546854 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (386164306693286374) 538658478 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (44547476746552006) 811256361 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (114727098277351319) 639500023 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (246561439183871993) 481627294 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (495158881254230572) 373824238 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_5Join : (word 1682662037 830841268 797244478 558273631 1325941020 1847425397 2075940358 1110954391) + (word 712427122 0 0 0 0 0 0 0) * (word 1771022576 1325399832 442546854 538658478 811256361 639500023 481627294 373824238) = (word 1687377148 2115442833 205043066 821125112 146974302 858473436 309867504 1883257197) := by
  exact scalar_horner_cells 712427122 1682662037 830841268 797244478 558273631 1325941020 1847425397 2075940358 1110954391 1771022576 1325399832 442546854 538658478 811256361 639500023 481627294 373824238 1687377148 2115442833 205043066 821125112 146974302 858473436 309867504 1883257197
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1261724518499368309) 1687377148 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (944250788641884772) 2115442833 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (315282382342618666) 205043066 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (383754909780713947) 821125112 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (577961035797364062) 146974302 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (455597162752249203) 858473436 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (343124349017008226) 309867504 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (266322527123137427) 1883257197 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_5 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) (word 231802271 0 0 0 0 0 0 0) = (word 1687377148 2115442833 205043066 821125112 146974302 858473436 309867504 1883257197) := by
  rw [natural_eval_four (n := 1),SecondEncoder14Double4,SecondEncoder14Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 712427122 0 0 0 0 0 0 0)*b) SecondEncoder14N2_5Even SecondEncoder14N2_5Odd) SecondEncoder14N2_5Join
theorem SecondEncoder14N2_9Even : (word 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041) + (word 231802271 0 0 0 0 0 0 0) * (word 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747) = (word 1162314515 776135322 808346676 745611181 174605832 472091813 1879358909 550499317) := by
  exact scalar_horner_cells 231802271 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747 1162314515 776135322 808346676 745611181 174605832 472091813 1879358909 550499317
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (213105847962521036) 1162314515 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (115813186120973221) 776135322 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (448862520841144329) 808346676 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (156683396927967805) 745611181 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (250519923400653042) 174605832 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (132947599206573663) 472091813 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (302204225786573685) 1879358909 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (364340493405071478) 550499317 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_9Odd : (word 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742) + (word 231802271 0 0 0 0 0 0 0) * (word 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285) = (word 505822640 1727820309 1107280286 421913672 4889373 1894803281 1038672527 924962371) := by
  exact scalar_horner_cells 231802271 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285 505822640 1727820309 1107280286 421913672 4889373 1894803281 1038672527 924962371
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (434057626542281591) 505822640 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (395392925581902475) 1727820309 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (77012235022273838) 1107280286 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (60431927562764095) 421913672 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (458947962237457826) 4889373 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (298149508241026182) 1894803281 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (472834140141072965) 1038672527 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (414382091877314977) 924962371 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_9Join : (word 1162314515 776135322 808346676 745611181 174605832 472091813 1879358909 550499317) + (word 712427122 0 0 0 0 0 0 0) * (word 505822640 1727820309 1107280286 421913672 4889373 1894803281 1038672527 924962371) = (word 522559920 1958892486 613153329 1063795856 554731282 1709695829 426252399 1989271580) := by
  exact scalar_horner_cells 712427122 1162314515 776135322 808346676 745611181 174605832 472091813 1879358909 550499317 505822640 1727820309 1107280286 421913672 4889373 1894803281 1038672527 924962371 522559920 1958892486 613153329 1063795856 554731282 1709695829 426252399 1989271580
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (360361768819956595) 522559920 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1230946050850156020) 1958892486 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (788856508210663568) 613153329 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (300582743821023165) 1063795856 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3483322109380338) 554731282 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1349909248711079095) 1709695829 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (739978480990436203) 426252399 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (658968280480325579) 1989271580 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_9 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) (word 231802271 0 0 0 0 0 0 0) = (word 522559920 1958892486 613153329 1063795856 554731282 1709695829 426252399 1989271580) := by
  rw [natural_eval_four (n := 1),SecondEncoder14Double4,SecondEncoder14Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 712427122 0 0 0 0 0 0 0)*b) SecondEncoder14N2_9Even SecondEncoder14N2_9Odd) SecondEncoder14N2_9Join
theorem SecondEncoder14N2_13Even : (word 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509) + (word 231802271 0 0 0 0 0 0 0) * (word 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963) = (word 1485864912 1826413634 180701161 177297206 1712384127 864804059 683614447 1653597462) := by
  exact scalar_horner_cells 231802271 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963 1485864912 1826413634 180701161 177297206 1712384127 864804059 683614447 1653597462
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (453911504680862617) 1485864912 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (425229865903418276) 1826413634 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (386084046281506079) 180701161 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (439194278248361337) 177297206 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (439569228280730811) 1712384127 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (153576138533806973) 864804059 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (75200806372559735) 683614447 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (376631395970958482) 1653597462 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_13Odd : (word 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964) + (word 231802271 0 0 0 0 0 0 0) * (word 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140) = (word 2058092966 1684821193 63330569 1397771133 1345421175 798144076 665819903 569007851) := by
  exact scalar_horner_cells 231802271 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140 2058092966 1684821193 63330569 1397771133 1345421175 798144076 665819903 569007851
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (88072219136767800) 2058092966 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (131076216597314186) 1684821193 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (275028726803343026) 63330569 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (258198718407618242) 1397771133 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (474608342044849132) 1345421175 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (274800415666742081) 798144076 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (55362702463613652) 665819903 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (261617408465663904) 569007851 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_13Join : (word 1485864912 1826413634 180701161 177297206 1712384127 864804059 683614447 1653597462) + (word 712427122 0 0 0 0 0 0 0) * (word 2058092966 1684821193 63330569 1397771133 1345421175 798144076 665819903 569007851) = (word 698737928 514117414 660371926 670517973 1176919366 1789926277 2072498882 468339590) := by
  exact scalar_horner_cells 712427122 1485864912 1826413634 180701161 177297206 1712384127 864804059 683614447 1653597462 2058092966 1684821193 63330569 1397771133 1345421175 798144076 665819903 569007851 698737928 514117414 660371926 670517973 1176919366 1789926277 2072498882 468339590
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1466241250061688764) 698737928 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1200312315440010180) 514117414 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (45118415187993579) 660371926 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (995810065675166432) 670517973 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (958514537295492477) 1176919366 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (568619487870833331) 1789926277 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (474348157948223613) 2072498882 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (405376627336932284) 468339590 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_13 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) (word 231802271 0 0 0 0 0 0 0) = (word 698737928 514117414 660371926 670517973 1176919366 1789926277 2072498882 468339590) := by
  rw [natural_eval_four (n := 1),SecondEncoder14Double4,SecondEncoder14Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 712427122 0 0 0 0 0 0 0)*b) SecondEncoder14N2_13Even SecondEncoder14N2_13Odd) SecondEncoder14N2_13Join
theorem SecondEncoder14N1_1Even : (word 596656883 556514986 267263388 1388620887 931133920 436335247 1378626467 951510470) + (word 348328412 0 0 0 0 0 0 0) * (word 1687377148 2115442833 205043066 821125112 146974302 858473436 309867504 1883257197) = (word 1461080902 613236964 446736616 1802169090 1054405737 1536335174 2142940083 1207211756) := by
  exact scalar_horner_cells 348328412 596656883 556514986 267263388 1388620887 931133920 436335247 1378626467 951510470 1687377148 2115442833 205043066 821125112 146974302 858473436 309867504 1883257197 1461080902 613236964 446736616 1802169090 1054405737 1536335174 2142940083 1207211756
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (587761403004585859) 1461080902 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (736868843252186182) 613236964 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (71422325838654580) 446736616 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (286021207704903031) 1802169090 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (51195326151602344) 1054405737 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (299030689142398879) 1536335174 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (107935656977350115) 2142940083 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (655991989770091634) 1207211756 2147483647).mpr (by norm_num))
theorem SecondEncoder14N1_1Odd : (word 522559920 1958892486 613153329 1063795856 554731282 1709695829 426252399 1989271580) + (word 348328412 0 0 0 0 0 0 0) * (word 698737928 514117414 660371926 670517973 1176919366 1789926277 2072498882 468339590) = (word 163930340 51401255 679498626 782187677 99433481 850426395 217027645 109564902) := by
  exact scalar_horner_cells 348328412 522559920 1958892486 613153329 1063795856 554731282 1709695829 426252399 1989271580 698737928 514117414 660371926 670517973 1176919366 1789926277 2072498882 468339590 163930340 51401255 679498626 782187677 99433481 850426395 217027645 109564902
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (243390273386970256) 163930340 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (179081704359059054) 51401255 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (230026304926114841) 679498626 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (233560461816344732) 782187677 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (409954454365558074) 99433481 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (623482179374177953) 850426395 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (721910244865087783) 217027645 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (163135987650702660) 109564902 2147483647).mpr (by norm_num))
theorem SecondEncoder14N1_1Join : (word 1461080902 613236964 446736616 1802169090 1054405737 1536335174 2142940083 1207211756) + (word 864692185 0 0 0 0 0 0 0) * (word 163930340 51401255 679498626 782187677 99433481 850426395 217027645 109564902) = (word 1543463164 1227400251 1988302933 956889967 324215443 2109424091 192678348 284977609) := by
  exact scalar_horner_cells 864692185 1461080902 613236964 446736616 1802169090 1054405737 1536335174 2142940083 1207211756 163930340 51401255 679498626 782187677 99433481 850426395 217027645 109564902 1543463164 1227400251 1988302933 956889967 324215443 2109424091 192678348 284977609
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (141749285343473802) 1543463164 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (44446264110929139) 1227400251 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (587557152067174426) 1988302933 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (676351573307373335) 956889967 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (85979355002451722) 324215443 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (735357059210558249) 2109424091 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (187662110703394408) 192678348 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (94739915716902626) 284977609 2147483647).mpr (by norm_num))
theorem SecondEncoder14N1_1 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) (word 348328412 0 0 0 0 0 0 0) = (word 1543463164 1227400251 1988302933 956889967 324215443 2109424091 192678348 284977609) := by
  rw [natural_eval_four (n := 4),SecondEncoder14Double2,SecondEncoder14Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+0) = 1+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder14N2_1]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+1) = 5+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder14N2_5]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+2) = 9+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder14N2_9]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+3) = 13+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder14N2_13]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 864692185 0 0 0 0 0 0 0)*b) SecondEncoder14N1_1Even SecondEncoder14N1_1Odd) SecondEncoder14N1_1Join
theorem SecondEncoder14N2_2Even : (word 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473) + (word 231802271 0 0 0 0 0 0 0) * (word 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432) = (word 646975891 1382955968 396565944 1700349357 864600808 92441125 1261347942 1599652629) := by
  exact scalar_horner_cells 231802271 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432 646975891 1382955968 396565944 1700349357 864600808 92441125 1261347942 1599652629
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (280868431207882976) 646975891 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (465249926176337681) 1382955968 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (461465107668678036) 396565944 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (411256449531846286) 1700349357 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (40781080393350798) 864600808 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (298436393074034050) 92441125 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (148731525344384853) 1261347942 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (246100399185206545) 1599652629 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_2Odd : (word 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874) + (word 231802271 0 0 0 0 0 0 0) * (word 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147) = (word 1980817871 670190065 525629307 2127042275 577819391 839748345 1079901405 21256693) := by
  exact scalar_horner_cells 231802271 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147 1980817871 670190065 525629307 2127042275 577819391 839748345 1079901405 21256693
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (400932540290962885) 1980817871 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (458037741221559333) 670190065 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (108264323437245395) 525629307 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (431264159960647156) 2127042275 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (165207240391455943) 577819391 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (210366184639876381) 839748345 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (148822348688820887) 1079901405 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (298772300247429711) 21256693 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_2Join : (word 646975891 1382955968 396565944 1700349357 864600808 92441125 1261347942 1599652629) + (word 712427122 0 0 0 0 0 0 0) * (word 1980817871 670190065 525629307 2127042275 577819391 839748345 1079901405 21256693) = (word 2068828788 769269920 717241891 282613066 1877929241 1114105526 198491705 1991633581) := by
  exact scalar_horner_cells 712427122 646975891 1382955968 396565944 1700349357 864600808 92441125 1261347942 1599652629 1980817871 670190065 525629307 2127042275 577819391 839748345 1079901405 21256693 2068828788 769269920 717241891 282613066 1877929241 1114105526 198491705 1991633581
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1411188375689673153) 2068828788 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (477461580583898898) 769269920 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (374472574821430398) 717241891 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1515362608050931907) 282613066 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (411654206630523510) 1877929241 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (598259496725054215) 1114105526 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (769351051269254352) 198491705 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (15143846216880175) 1991633581 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_2 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) (word 231802271 0 0 0 0 0 0 0) = (word 2068828788 769269920 717241891 282613066 1877929241 1114105526 198491705 1991633581) := by
  rw [natural_eval_four (n := 1),SecondEncoder14Double4,SecondEncoder14Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 712427122 0 0 0 0 0 0 0)*b) SecondEncoder14N2_2Even SecondEncoder14N2_2Odd) SecondEncoder14N2_2Join
theorem SecondEncoder14N2_6Even : (word 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071) + (word 231802271 0 0 0 0 0 0 0) * (word 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243) = (word 622353418 1539935483 1149279590 2120022120 34747050 1413164836 1379447268 250837481) := by
  exact scalar_horner_cells 231802271 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243 622353418 1539935483 1149279590 2120022120 34747050 1413164836 1379447268 250837481
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (324614678822376801) 622353418 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (97979340218785178) 1539935483 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (405231309946963441) 1149279590 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (23934725273085798) 2120022120 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (24817403391237138) 34747050 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (273436744838565018) 1413164836 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (255738505288716355) 1379447268 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (186471307456971924) 250837481 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_6Odd : (word 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363) + (word 231802271 0 0 0 0 0 0 0) * (word 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641) = (word 2046809407 1199176177 1030071134 1095893019 1781475797 777447724 1801678070 2022416155) := by
  exact scalar_horner_cells 231802271 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641 2046809407 1199176177 1030071134 1095893019 1781475797 777447724 1801678070 2022416155
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (469774019901907785) 2046809407 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (312869307502225405) 1199176177 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (149820153293249049) 1030071134 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (44386658423315775) 1095893019 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (312311406865419954) 1781475797 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (463109895839568174) 777447724 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (492586504363139925) 1801678070 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (357140227021733074) 2022416155 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_6Join : (word 622353418 1539935483 1149279590 2120022120 34747050 1413164836 1379447268 250837481) + (word 712427122 0 0 0 0 0 0 0) * (word 2046809407 1199176177 1030071134 1095893019 1781475797 777447724 1801678070 2022416155) = (word 561459982 1580702099 97543104 286485333 584422232 1894682933 1137295703 647946686) := by
  exact scalar_horner_cells 712427122 622353418 1539935483 1149279590 2120022120 34747050 1413164836 1379447268 250837481 2046809407 1199176177 1030071134 1095893019 1781475797 777447724 1801678070 2022416155 561459982 1580702099 97543104 286485333 584422232 1894682933 1137295703 647946686
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1458202535733890072) 561459982 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (854325634091008077) 1580702099 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (733850614600175938) 97543104 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (780743911666083438) 286485333 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1269171675004113284) 584422232 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (553874845927935164) 1894682933 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1283564323560061808) 1137295703 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1440824121043793391) 647946686 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_6 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) (word 231802271 0 0 0 0 0 0 0) = (word 561459982 1580702099 97543104 286485333 584422232 1894682933 1137295703 647946686) := by
  rw [natural_eval_four (n := 1),SecondEncoder14Double4,SecondEncoder14Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 712427122 0 0 0 0 0 0 0)*b) SecondEncoder14N2_6Even SecondEncoder14N2_6Odd) SecondEncoder14N2_6Join
theorem SecondEncoder14N2_10Even : (word 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547) + (word 231802271 0 0 0 0 0 0 0) * (word 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058) = (word 2104249159 105003166 857106424 1457703074 1502392401 789249213 1137959208 2058407990) := by
  exact scalar_horner_cells 231802271 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058 2104249159 105003166 857106424 1457703074 1502392401 789249213 1137959208 2058407990
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (249778693432246908) 2104249159 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (432411859098910727) 105003166 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (374984425541073734) 857106424 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (43896545034821961) 1457703074 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (319357916759950247) 1502392401 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (310315729992683447) 789249213 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (52711563506571106) 1137959208 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (334696763793778265) 2058407990 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_10Odd : (word 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010) + (word 231802271 0 0 0 0 0 0 0) * (word 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762) = (word 1754032690 352726602 365733210 1353353658 1775579256 1360646010 1704845663 1864772001) := by
  exact scalar_horner_cells 231802271 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762 1754032690 352726602 365733210 1353353658 1775579256 1360646010 1704845663 1864772001
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (213786336729849630) 1754032690 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (307136111581321461) 352726602 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (289719183846019386) 365733210 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (209622930325836759) 1353353658 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (489998838082013639) 1775579256 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (301356993576995405) 1360646010 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (23184190060701076) 1704845663 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (470325362523917512) 1864772001 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_10Join : (word 2104249159 105003166 857106424 1457703074 1502392401 789249213 1137959208 2058407990) + (word 712427122 0 0 0 0 0 0 0) * (word 1754032690 352726602 365733210 1353353658 1775579256 1360646010 1704845663 1864772001) = (word 1875990508 736467725 852690626 1138280686 140852806 69564077 972148864 1022855442) := by
  exact scalar_horner_cells 712427122 2104249159 105003166 857106424 1457703074 1502392401 789249213 1137959208 2058407990 1754032690 352726602 365733210 1353353658 1775579256 1360646010 1704845663 1864772001 1875990508 736467725 852690626 1138280686 140852806 69564077 972148864 1022855442
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1249620463334867339) 1875990508 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (251291998020702610) 736467725 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (260558259077228044) 852690626 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (964165853074815350) 1138280686 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1264970820737373633) 140852806 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (969361121754332433) 69564077 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1214578290283231094) 972148864 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1328514151917019112) 1022855442 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_10 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) (word 231802271 0 0 0 0 0 0 0) = (word 1875990508 736467725 852690626 1138280686 140852806 69564077 972148864 1022855442) := by
  rw [natural_eval_four (n := 1),SecondEncoder14Double4,SecondEncoder14Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 712427122 0 0 0 0 0 0 0)*b) SecondEncoder14N2_10Even SecondEncoder14N2_10Odd) SecondEncoder14N2_10Join
theorem SecondEncoder14N2_14Even : (word 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597) + (word 231802271 0 0 0 0 0 0 0) * (word 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208) = (word 719620569 1409070250 1756644053 996908129 1443159394 1964903034 1283449829 504842286) := by
  exact scalar_horner_cells 231802271 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208 719620569 1409070250 1756644053 996908129 1443159394 1964903034 1283449829 504842286
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (232846756301115409) 719620569 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (237040341581590220) 1409070250 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (362916895489365209) 1756644053 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (332089056159857128) 996908129 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (337783519665505470) 1443159394 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (36746470822048010) 1964903034 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (373953320284244677) 1283449829 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (226416625259019965) 504842286 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_14Odd : (word 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824) + (word 231802271 0 0 0 0 0 0 0) * (word 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825) = (word 1787606703 1380282534 1058816727 1695648186 1776164157 246629696 1863994203 1209664435) := by
  exact scalar_horner_cells 231802271 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825 1787606703 1380282534 1058816727 1695648186 1776164157 246629696 1863994203 1209664435
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (198178356897550939) 1787606703 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (218141005842969721) 1380282534 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (237143272270021054) 1058816727 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (325076719592258207) 1695648186 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (245752253607833727) 1776164157 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (222672968298599803) 246629696 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (357111246571494857) 1863994203 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (429083580525785399) 1209664435 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_14Join : (word 719620569 1409070250 1756644053 996908129 1443159394 1964903034 1283449829 504842286) + (word 712427122 0 0 0 0 0 0 0) * (word 1787606703 1380282534 1058816727 1695648186 1776164157 246629696 1863994203 1209664435) = (word 14436514 1876452125 151397992 1862555458 1690840841 417519554 1800113570 49729759) := by
  exact scalar_horner_cells 712427122 719620569 1409070250 1756644053 996908129 1443159394 1964903034 1283449829 504842286 1787606703 1380282534 1058816727 1695648186 1776164157 246629696 1863994203 1209664435 14436514 1876452125 151397992 1862555458 1690840841 417519554 1800113570 49729759
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1273539499405819335) 14436514 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (983350714653557398) 1876452125 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (754329755298713747) 151397992 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1208025758073408821) 1862555458 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1265387520014225548) 1690840841 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (175705686485917946) 417519554 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1327960026751423595) 1800113570 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (861797752517648356) 49729759 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_14 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) (word 231802271 0 0 0 0 0 0 0) = (word 14436514 1876452125 151397992 1862555458 1690840841 417519554 1800113570 49729759) := by
  rw [natural_eval_four (n := 1),SecondEncoder14Double4,SecondEncoder14Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 712427122 0 0 0 0 0 0 0)*b) SecondEncoder14N2_14Even SecondEncoder14N2_14Odd) SecondEncoder14N2_14Join
theorem SecondEncoder14N1_2Even : (word 2068828788 769269920 717241891 282613066 1877929241 1114105526 198491705 1991633581) + (word 348328412 0 0 0 0 0 0 0) * (word 561459982 1580702099 97543104 286485333 584422232 1894682933 1137295703 647946686) = (word 691749050 1561732044 2091328256 1882015250 804313594 2025953061 1330741508 104543915) := by
  exact scalar_horner_cells 348328412 2068828788 769269920 717241891 282613066 1877929241 1114105526 198491705 1991633581 561459982 1580702099 97543104 286485333 584422232 1894682933 1137295703 647946686 691749050 1561732044 2091328256 1882015250 804313594 2025953061 1330741508 104543915
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (195572466000437372) 691749050 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (550603452759006708) 1561732044 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (33977035235112739) 2091328256 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (99790981387794262) 1882015250 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (203570869887984825) 804313594 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (659971898409497922) 2025953061 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (396152406398905341) 1330741508 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (225698242186676213) 104543915 2147483647).mpr (by norm_num))
theorem SecondEncoder14N1_2Odd : (word 1875990508 736467725 852690626 1138280686 140852806 69564077 972148864 1022855442) + (word 348328412 0 0 0 0 0 0 0) * (word 14436514 1876452125 151397992 1862555458 1690840841 417519554 1800113570 49729759) = (word 1232879667 2108356535 1062708931 648480099 130097507 2084184616 253008876 860482757) := by
  exact scalar_horner_cells 348328412 1875990508 736467725 852690626 1138280686 140852806 69564077 972148864 1022855442 14436514 1876452125 151397992 1862555458 1690840841 417519554 1800113570 49729759 1232879667 2108356535 1062708931 648480099 130097507 2084184616 253008876 860482757
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5028649872426276) 1232879667 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (653621589631743225) 2108356535 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (52736222986039330) 1062708931 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (648780986085353382) 648480099 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (588967905231127298) 130097507 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (145433923293332325) 2084184616 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (627030702229899704) 253008876 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (17322289004468150) 860482757 2147483647).mpr (by norm_num))
theorem SecondEncoder14N1_2Join : (word 691749050 1561732044 2091328256 1882015250 804313594 2025953061 1330741508 104543915) + (word 864692185 0 0 0 0 0 0 0) * (word 1232879667 2108356535 1062708931 648480099 130097507 2084184616 253008876 860482757) = (word 1131037535 520012049 1610251765 1434529853 1782156756 886170115 1389698330 953138345) := by
  exact scalar_horner_cells 864692185 691749050 1561732044 2091328256 1882015250 804313594 2025953061 1330741508 104543915 1232879667 2108356535 1062708931 648480099 130097507 2084184616 253008876 860482757 1131037535 520012049 1610251765 1434529853 1782156756 886170115 1389698330 953138345
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1066061413792051445) 1131037535 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1823079420569911019) 520012049 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (918916109656732491) 1610251765 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (560735675615341565) 1434529853 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (112494298395196389) 1782156756 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1802178151578379021) 886170115 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (218774799143575568) 1389698330 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (744052715409697960) 953138345 2147483647).mpr (by norm_num))
theorem SecondEncoder14N1_2 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) (word 348328412 0 0 0 0 0 0 0) = (word 1131037535 520012049 1610251765 1434529853 1782156756 886170115 1389698330 953138345) := by
  rw [natural_eval_four (n := 4),SecondEncoder14Double2,SecondEncoder14Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+0) = 2+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder14N2_2]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+1) = 6+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder14N2_6]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+2) = 10+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder14N2_10]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+3) = 14+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder14N2_14]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 864692185 0 0 0 0 0 0 0)*b) SecondEncoder14N1_2Even SecondEncoder14N1_2Odd) SecondEncoder14N1_2Join
theorem SecondEncoder14N2_3Even : (word 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197) + (word 231802271 0 0 0 0 0 0 0) * (word 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545) = (word 999246028 2024325172 1974297 1356977532 809345681 1277375604 176859317 729795666) := by
  exact scalar_horner_cells 231802271 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545 999246028 2024325172 1974297 1356977532 809345681 1277375604 176859317 729795666
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (175249041849979046) 999246028 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (437831272224638403) 2024325172 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (457247436506476507) 1974297 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (479964421822577482) 1356977532 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (154398362722144661) 809345681 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (332298240674895226) 1277375604 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (248690771994319572) 176859317 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (224328629281478892) 729795666 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_3Odd : (word 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592) + (word 231802271 0 0 0 0 0 0 0) * (word 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735) = (word 1312979933 1693295722 1615736891 2137273502 1105117775 1872267179 1096023560 1028107793) := by
  exact scalar_horner_cells 231802271 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735 1312979933 1693295722 1615736891 2137273502 1105117775 1872267179 1096023560 1028107793
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (285912157996119214) 1312979933 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (178562006368444933) 1693295722 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (68701864658864197) 1615736891 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (30299278409525902) 2137273502 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (376934297990888145) 1105117775 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (41567288049085751) 1872267179 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (233361534277508064) 1096023560 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (421429218481880777) 1028107793 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_3Join : (word 999246028 2024325172 1974297 1356977532 809345681 1277375604 176859317 729795666) + (word 712427122 0 0 0 0 0 0 0) * (word 1312979933 1693295722 1615736891 2137273502 1105117775 1872267179 1096023560 1028107793) = (word 1959513721 100504809 1700938133 1665830653 1811774203 852851391 365438550 3594264) := by
  exact scalar_horner_cells 712427122 999246028 2024325172 1974297 1356977532 809345681 1277375604 176859317 729795666 1312979933 1693295722 1615736891 2137273502 1105117775 1872267179 1096023560 1028107793 1959513721 100504809 1700938133 1665830653 1811774203 852851391 365438550 3594264
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (935402515910188854) 1959513721 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1206349799943697256) 100504809 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1151094783166331999) 1700938133 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1522651611313698776) 1665830653 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (787315876723639231) 1811774203 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1333853919227404442) 852851391 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (780836910671853637) 365438550 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (732451876802557412) 3594264 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_3 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) (word 231802271 0 0 0 0 0 0 0) = (word 1959513721 100504809 1700938133 1665830653 1811774203 852851391 365438550 3594264) := by
  rw [natural_eval_four (n := 1),SecondEncoder14Double4,SecondEncoder14Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 712427122 0 0 0 0 0 0 0)*b) SecondEncoder14N2_3Even SecondEncoder14N2_3Odd) SecondEncoder14N2_3Join
theorem SecondEncoder14N2_7Even : (word 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856) + (word 231802271 0 0 0 0 0 0 0) * (word 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086) = (word 989765675 1219071909 510394388 1614650684 750682492 1557967209 2056613857 1579447401) := by
  exact scalar_horner_cells 231802271 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086 989765675 1219071909 510394388 1614650684 750682492 1557967209 2056613857 1579447401
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (313650149526733279) 989765675 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (169645323079395482) 1219071909 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (15568013558112775) 510394388 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (375487433540738451) 1614650684 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (54767742204074891) 750682492 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (292891258903040849) 1557967209 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (193069180037732631) 2056613857 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (178333621368738162) 1579447401 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_7Odd : (word 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752) + (word 231802271 0 0 0 0 0 0 0) * (word 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067) = (word 135240823 2077413654 1163907002 1544666365 1695445122 359113800 935996675 1286277576) := by
  exact scalar_horner_cells 231802271 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067 135240823 2077413654 1163907002 1544666365 1695445122 359113800 935996675 1286277576
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (209336987365158580) 135240823 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (332446213835629811) 2077413654 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (467398854860783146) 1163907002 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (132249985921452971) 1544666365 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (217724357823392310) 1695445122 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (171351792182238512) 359113800 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (214143690075576297) 935996675 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (211270170475093909) 1286277576 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_7Join : (word 989765675 1219071909 510394388 1614650684 750682492 1557967209 2056613857 1579447401) + (word 712427122 0 0 0 0 0 0 0) * (word 135240823 2077413654 1163907002 1544666365 1695445122 359113800 935996675 1286277576) = (word 209514852 528073310 2021666034 1433974017 698591815 509437980 22145245 931054393) := by
  exact scalar_horner_cells 712427122 989765675 1219071909 510394388 1614650684 750682492 1557967209 2056613857 1579447401 135240823 2077413654 1163907002 1544666365 1695445122 359113800 935996675 1286277576 209514852 528073310 2021666034 1433974017 698591815 509437980 22145245 931054393
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (96349231296567081) 209514852 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1480005831941795697) 528073310 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (829198916220902632) 2021666034 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1100462214481802214) 1433974017 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1207881089526081376) 698591815 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (255842412562450809) 509437980 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (666829419428433207) 22145245 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (916379033142263673) 931054393 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_7 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) (word 231802271 0 0 0 0 0 0 0) = (word 209514852 528073310 2021666034 1433974017 698591815 509437980 22145245 931054393) := by
  rw [natural_eval_four (n := 1),SecondEncoder14Double4,SecondEncoder14Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 712427122 0 0 0 0 0 0 0)*b) SecondEncoder14N2_7Even SecondEncoder14N2_7Odd) SecondEncoder14N2_7Join
theorem SecondEncoder14N2_11Even : (word 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563) + (word 231802271 0 0 0 0 0 0 0) * (word 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138) = (word 326039360 1662806858 839087815 38329049 820597020 302529290 1539567561 1898440766) := by
  exact scalar_horner_cells 231802271 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138 326039360 1662806858 839087815 38329049 820597020 302529290 1539567561 1898440766
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (310606350638905751) 326039360 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (248917122551628207) 1662806858 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (120724092590074607) 839087815 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (442960371720744608) 38329049 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (138814776134269569) 820597020 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (288385055272149422) 302529290 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (468249965282775568) 1539567561 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (472194472194392961) 1898440766 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_11Odd : (word 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091) + (word 231802271 0 0 0 0 0 0 0) * (word 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183) = (word 3467923 1731439335 1465177769 653422776 514156762 1810756346 779260418 589366908) := by
  exact scalar_horner_cells 231802271 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183 3467923 1731439335 1465177769 653422776 514156762 1810756346 779260418 589366908
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (322798881995705044) 3467923 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (107310015122583328) 1731439335 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (84129934636683060) 1465177769 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (391012343482949993) 653422776 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (18498063872162066) 514156762 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (420072720416712487) 1810756346 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (101498504662311246) 779260418 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (30461643805201684) 589366908 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_11Join : (word 326039360 1662806858 839087815 38329049 820597020 302529290 1539567561 1898440766) + (word 712427122 0 0 0 0 0 0 0) * (word 3467923 1731439335 1465177769 653422776 514156762 1810756346 779260418 589366908) = (word 1447079112 486795230 2091951123 254348711 1750160535 1391854792 1477128759 28320384) := by
  exact scalar_horner_cells 712427122 326039360 1662806858 839087815 38329049 820597020 302529290 1539567561 1898440766 3467923 1731439335 1465177769 653422776 514156762 1810756346 779260418 589366908 1447079112 486795230 2091951123 254348711 1750160535 1391854792 1477128759 28320384
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2470642728246966) 1447079112 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1233524344014450728) 486795230 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1043832382026138633) 2091951123 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (465516107793259721) 254348711 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (366299223029095984) 1750160535 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1290031932526545502) 1391854792 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (555166258423824557) 1477128759 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (419880971966919542) 28320384 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_11 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) (word 231802271 0 0 0 0 0 0 0) = (word 1447079112 486795230 2091951123 254348711 1750160535 1391854792 1477128759 28320384) := by
  rw [natural_eval_four (n := 1),SecondEncoder14Double4,SecondEncoder14Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 712427122 0 0 0 0 0 0 0)*b) SecondEncoder14N2_11Even SecondEncoder14N2_11Odd) SecondEncoder14N2_11Join
theorem SecondEncoder14N2_15Even : (word 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518) + (word 231802271 0 0 0 0 0 0 0) * (word 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376) = (word 1928787245 643256974 1125710707 1044246477 1058102968 1629392138 1490130785 851706165) := by
  exact scalar_horner_cells 231802271 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376 1928787245 643256974 1125710707 1044246477 1058102968 1629392138 1490130785 851706165
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (411099565342452589) 1928787245 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (429101517890281329) 643256974 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (376657880358890178) 1125710707 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (210865468349851072) 1044246477 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (482565951933155422) 1058102968 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (243362400514693994) 1629392138 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (339481049700855539) 1490130785 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (21869473949064414) 851706165 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_15Odd : (word 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715) + (word 231802271 0 0 0 0 0 0 0) * (word 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641) = (word 1516573013 1878461599 1019490011 372090962 1065874573 981542303 1685995017 1897024995) := by
  exact scalar_horner_cells 231802271 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641 1516573013 1878461599 1019490011 372090962 1065874573 981542303 1685995017 1897024995
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7470583875894380) 1516573013 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (475746773051288137) 1878461599 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (364656455290528929) 1019490011 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (444019360665351631) 372090962 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (73693268939658567) 1065874573 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (50851133842248691) 981542303 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (272430498698920409) 1685995017 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (266040311278467426) 1897024995 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_15Join : (word 1928787245 643256974 1125710707 1044246477 1058102968 1629392138 1490130785 851706165) + (word 712427122 0 0 0 0 0 0 0) * (word 1516573013 1878461599 1019490011 372090962 1065874573 981542303 1685995017 1897024995) = (word 1821079048 579657942 701365610 2146033669 550691733 1382871539 1887492588 2135764998) := by
  exact scalar_horner_cells 712427122 1928787245 643256974 1125710707 1044246477 1058102968 1629392138 1490130785 851706165 1516573013 1878461599 1019490011 372090962 1065874573 981542303 1685995017 1897024995 1821079048 579657942 701365610 2146033669 550691733 1382871539 1887492588 2135764998
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1080447748883245831) 1821079048 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1338266991406345052) 579657942 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (726312335570189049) 701365610 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (265087694224117841) 2146033669 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (759357955513471874) 550691733 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (699277359676934104) 1382871539 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1201148579157781859) 1887492588 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1351492058401620555) 2135764998 2147483647).mpr (by norm_num))
theorem SecondEncoder14N2_15 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) (word 231802271 0 0 0 0 0 0 0) = (word 1821079048 579657942 701365610 2146033669 550691733 1382871539 1887492588 2135764998) := by
  rw [natural_eval_four (n := 1),SecondEncoder14Double4,SecondEncoder14Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 712427122 0 0 0 0 0 0 0)*b) SecondEncoder14N2_15Even SecondEncoder14N2_15Odd) SecondEncoder14N2_15Join
theorem SecondEncoder14N1_3Even : (word 1959513721 100504809 1700938133 1665830653 1811774203 852851391 365438550 3594264) + (word 348328412 0 0 0 0 0 0 0) * (word 209514852 528073310 2021666034 1433974017 698591815 509437980 22145245 931054393) = (word 761623095 322820594 778477224 1554729714 1506315967 21343645 1295040668 1300809584) := by
  exact scalar_horner_cells 348328412 1959513721 100504809 1700938133 1665830653 1811774203 852851391 365438550 3594264 209514852 528073310 2021666034 1433974017 698591815 509437980 22145245 931054393 761623095 322820594 778477224 1554729714 1506315967 21343645 1295040668 1300809584
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (72979977647088745) 761623095 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (183942937592388529) 322820594 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (704203720918496141) 778477224 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (499493893856701657) 1554729714 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (243339379366921983) 1506315967 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (177451723438739151) 21343645 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7713818389639490) 1295040668 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (324312698202908180) 1300809584 2147483647).mpr (by norm_num))
theorem SecondEncoder14N1_3Odd : (word 1447079112 486795230 2091951123 254348711 1750160535 1391854792 1477128759 28320384) + (word 348328412 0 0 0 0 0 0 0) * (word 1821079048 579657942 701365610 2146033669 550691733 1382871539 1887492588 2135764998) = (word 2057558452 698351704 1846565481 546595352 578537230 975091683 373472019 695066243) := by
  exact scalar_horner_cells 348328412 1447079112 486795230 2091951123 254348711 1750160535 1391854792 1477128759 28320384 1821079048 579657942 701365610 2146033669 550691733 1382871539 1887492588 2135764998 2057558452 698351704 1846565481 546595352 578537230 975091683 373472019 695066243
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (634333574363390888) 2057558452 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (201911330926843334) 698351704 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (244305571254662443) 1846565481 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (747524500275652339) 546595352 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (191821578607578531) 578537230 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (481693448571720860) 975091683 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (657467297316939015) 373472019 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (743947630186843560) 695066243 2147483647).mpr (by norm_num))
theorem SecondEncoder14N1_3Join : (word 761623095 322820594 778477224 1554729714 1506315967 21343645 1295040668 1300809584) + (word 864692185 0 0 0 0 0 0 0) * (word 2057558452 698351704 1846565481 546595352 578537230 975091683 373472019 695066243) = (word 14487390 69089827 1274318996 1265787518 360051996 1679301250 7722529 1155323773) := by
  exact scalar_horner_cells 864692185 761623095 322820594 778477224 1554729714 1506315967 21343645 1295040668 1300809584 2057558452 698351704 1846565481 546595352 578537230 975091683 373472019 695066243 14487390 69089827 1274318996 1265787518 360051996 1679301250 7722529 1155323773
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1779154714386720715) 14487390 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (603859261153053834) 69089827 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1596710741289943209) 1274318996 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (472636730786453834) 1265787518 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (500256623018863517) 360051996 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (843154157969941000) 1679301250 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (322938337440512183) 7722529 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (601018349680220539) 1155323773 2147483647).mpr (by norm_num))
theorem SecondEncoder14N1_3 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) (word 348328412 0 0 0 0 0 0 0) = (word 14487390 69089827 1274318996 1265787518 360051996 1679301250 7722529 1155323773) := by
  rw [natural_eval_four (n := 4),SecondEncoder14Double2,SecondEncoder14Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+0) = 3+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder14N2_3]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+1) = 7+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder14N2_7]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+2) = 11+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder14N2_11]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+3) = 15+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder14N2_15]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 864692185 0 0 0 0 0 0 0)*b) SecondEncoder14N1_3Even SecondEncoder14N1_3Odd) SecondEncoder14N1_3Join
theorem SecondEncoder14N0_0Even : (word 1526490472 315660301 765420594 701473058 991329457 1327822429 785427029 192399378) + (word 1988253811 0 0 0 0 0 0 0) * (word 1543463164 1227400251 1988302933 956889967 324215443 2109424091 192678348 284977609) = (word 892383990 1144561097 1908675545 1819482194 1608244835 8748422 119618539 1594123002) := by
  exact scalar_horner_cells 1988253811 1526490472 315660301 765420594 701473058 991329457 1327822429 785427029 192399378 1543463164 1227400251 1988302933 956889967 324215443 2109424091 192678348 284977609 892383990 1144561097 1908675545 1819482194 1608244835 8748422 119618539 1594123002
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3068796519487608476) 892383990 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2440383226988766862) 1144561097 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3953250884725148257) 1908675545 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1902540124296887295) 1819482194 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (644622591121132730) 1608244835 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4194070489273783230) 8748422 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (383093460493611257) 119618539 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (566607817336317277) 1594123002 2147483647).mpr (by norm_num))
theorem SecondEncoder14N0_0Odd : (word 1131037535 520012049 1610251765 1434529853 1782156756 886170115 1389698330 953138345) + (word 1988253811 0 0 0 0 0 0 0) * (word 14487390 69089827 1274318996 1265787518 360051996 1679301250 7722529 1155323773) = (word 1183393248 136639982 2047155865 1771374066 244244992 863150207 2089729874 1565735000) := by
  exact scalar_horner_cells 1988253811 1131037535 520012049 1610251765 1434529853 1782156756 886170115 1389698330 953138345 14487390 69089827 1274318996 1265787518 360051996 1679301250 7722529 1155323773 1183393248 136639982 2047155865 1771374066 244244992 863150207 2089729874 1565735000
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (28804609509980825) 1183393248 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (137368112354092746) 136639982 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2533669601836945521) 2047155865 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2516706858014260951) 1771374066 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (715874754987313512) 244244992 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3338877111015733865) 863150207 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (15354349104506349) 2089729874 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2297076895559287248) 1565735000 2147483647).mpr (by norm_num))
theorem SecondEncoder14N0_0Join : (word 892383990 1144561097 1908675545 1819482194 1608244835 8748422 119618539 1594123002) + (word 1244149490 0 0 0 0 0 0 0) * (word 1183393248 136639982 2047155865 1771374066 244244992 863150207 2089729874 1565735000) = (word 615592895 15809023 665358887 1234114155 520663026 945974853 1130826782 425960655) := by
  exact scalar_horner_cells 1244149490 892383990 1144561097 1908675545 1819482194 1608244835 8748422 119618539 1594123002 1183393248 136639982 2047155865 1771374066 244244992 863150207 2089729874 1565735000 615592895 15809023 665358887 1234114155 520663026 945974853 1130826782 425960655
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1472318106861027510) 615592895 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (170000565063470277) 15809023 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2546967927298934395) 665358887 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2203854142632608534) 1234114155 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (303877283840098915) 520663026 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1073887889841192852) 945974853 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2599936357094482799) 1130826782 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1948008403319273002) 425960655 2147483647).mpr (by norm_num))
theorem SecondEncoder14N0_0 : naturalEval (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) (word 1988253811 0 0 0 0 0 0 0) = (word 615592895 15809023 665358887 1234114155 520663026 945974853 1130826782 425960655) := by
  rw [natural_eval_four (n := 16),SecondEncoder14Double0,SecondEncoder14Twice0]
  have hl0 : laneCoefficients 16 0 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+0) = 0+4*j.val
    omega
  rw [hl0]
  rw [SecondEncoder14N1_0]
  have hl1 : laneCoefficients 16 1 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+1) = 1+4*j.val
    omega
  rw [hl1]
  rw [SecondEncoder14N1_1]
  have hl2 : laneCoefficients 16 2 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+2) = 2+4*j.val
    omega
  rw [hl2]
  rw [SecondEncoder14N1_2]
  have hl3 : laneCoefficients 16 3 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+3) = 3+4*j.val
    omega
  rw [hl3]
  rw [SecondEncoder14N1_3]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1244149490 0 0 0 0 0 0 0)*b) SecondEncoder14N0_0Even SecondEncoder14N0_0Odd) SecondEncoder14N0_0Join
theorem SecondEncoder14Actual : ConcreteProjection.secondEncoder FinalMessageValues
    (parentIndex (pinnedQueries ⟨14,by omega⟩)) = Second14Value := by
  unfold ConcreteProjection.secondEncoder
  change naturalEval FinalMessageValues (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine16X ⟨53728,by omega⟩)) = _
  rw [SecondEncoder14X]
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1988253811:ZMod AspisCircleGroupOrder.P) = (word 1988253811 0 0 0 0 0 0 0) from embedded_scalar_word 1988253811,Second14Value]
  simpa only [Nat.one_mul,Nat.zero_add] using SecondEncoder14N0_0
#print axioms SecondEncoder14X
#print axioms SecondEncoder14Actual
end AspisRefine.PinnedArithmetic
