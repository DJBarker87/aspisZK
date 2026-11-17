import AspisPinnedSecondEncoder08
import AspisPinnedNaturalEvalCells
import AspisPinnedScalarHornerCells
import R1NaturalEmbedding
import AspisPinnedFinalCoordinates
import AspisPinnedSecondValue09
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 AspisCircleTensorBinding AspisCircleGroupOrder
open AspisRefine.Pinned
attribute [local irreducible] naturalEval FinalMessageValues word
theorem CirclePower246915072 : (g^(246915072:Nat)).val = (1248188164,157734113) := by
  exact circle_power_even 123457536 2105298037 1269357496 1248188164 157734113 CirclePower123457536 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2821011371944663353) 1248188164 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5344751689160070704) 157734113 2147483647).mpr (by norm_num))
theorem SecondEncoder09X : AspisV5FriReleasedLineGeometry.storedLine16X ⟨63160,by omega⟩ = (1248188164:ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine16X AspisV5FriReleasedLineGeometry.storedLine16Point AspisV5FriReleasedLineGeometry.line16Point
  change AspisCircleGroupOrder.X (g^(246915072:Int)) = _
  exact circle_nat_coordinate 246915072 1248188164 157734113 CirclePower246915072
theorem SecondEncoder09Double0 : doubledFactor ((word 1248188164 0 0 0 0 0 0 0)) 1 = (word 838570854 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1248188164 : ZMod AspisCircleGroupOrder.P) 1 = 838570854 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3115947385499381791) 838570854 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1248188164:ZMod AspisCircleGroupOrder.P) = (word 1248188164 0 0 0 0 0 0 0) from embedded_scalar_word 1248188164,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (838570854:ZMod AspisCircleGroupOrder.P) = (word 838570854 0 0 0 0 0 0 0) from embedded_scalar_word 838570854] at hm
  exact hm
theorem SecondEncoder09Double1 : doubledFactor ((word 838570854 0 0 0 0 0 0 0)) 1 = (word 2093854692 0 0 0 0 0 0 0) := by
  have h : doubledFactor (838570854 : ZMod AspisCircleGroupOrder.P) 1 = 2093854692 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1406402154356578631) 2093854692 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (838570854:ZMod AspisCircleGroupOrder.P) = (word 838570854 0 0 0 0 0 0 0) from embedded_scalar_word 838570854,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (2093854692:ZMod AspisCircleGroupOrder.P) = (word 2093854692 0 0 0 0 0 0 0) from embedded_scalar_word 2093854692] at hm
  exact hm
theorem SecondEncoder09Double2 : doubledFactor ((word 2093854692 0 0 0 0 0 0 0)) 1 = (word 191014081 0 0 0 0 0 0 0) := by
  have h : doubledFactor (2093854692 : ZMod AspisCircleGroupOrder.P) 1 = 191014081 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (8768454942420829727) 191014081 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (2093854692:ZMod AspisCircleGroupOrder.P) = (word 2093854692 0 0 0 0 0 0 0) from embedded_scalar_word 2093854692,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (191014081:ZMod AspisCircleGroupOrder.P) = (word 191014081 0 0 0 0 0 0 0) from embedded_scalar_word 191014081] at hm
  exact hm
theorem SecondEncoder09Double3 : doubledFactor ((word 191014081 0 0 0 0 0 0 0)) 1 = (word 1235104685 0 0 0 0 0 0 0) := by
  have h : doubledFactor (191014081 : ZMod AspisCircleGroupOrder.P) 1 = 1235104685 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (72972758280549121) 1235104685 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (191014081:ZMod AspisCircleGroupOrder.P) = (word 191014081 0 0 0 0 0 0 0) from embedded_scalar_word 191014081,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1235104685:ZMod AspisCircleGroupOrder.P) = (word 1235104685 0 0 0 0 0 0 0) from embedded_scalar_word 1235104685] at hm
  exact hm
theorem SecondEncoder09Double4 : doubledFactor ((word 1235104685 0 0 0 0 0 0 0)) 1 = (word 1352872643 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1235104685 : ZMod AspisCircleGroupOrder.P) 1 = 1352872643 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3050967165817898449) 1352872643 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1235104685:ZMod AspisCircleGroupOrder.P) = (word 1235104685 0 0 0 0 0 0 0) from embedded_scalar_word 1235104685,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1352872643:ZMod AspisCircleGroupOrder.P) = (word 1352872643 0 0 0 0 0 0 0) from embedded_scalar_word 1352872643] at hm
  exact hm
theorem SecondEncoder09Double5 : doubledFactor ((word 1352872643 0 0 0 0 0 0 0)) 1 = (word 39788576 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1352872643 : ZMod AspisCircleGroupOrder.P) 1 = 39788576 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3660528776355610897) 39788576 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1352872643:ZMod AspisCircleGroupOrder.P) = (word 1352872643 0 0 0 0 0 0 0) from embedded_scalar_word 1352872643,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (39788576:ZMod AspisCircleGroupOrder.P) = (word 39788576 0 0 0 0 0 0 0) from embedded_scalar_word 39788576] at hm
  exact hm
theorem SecondEncoder09Twice0 : doubledFactor (word 1248188164 0 0 0 0 0 0 0) 2 = (word 2093854692 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder09Double0,SecondEncoder09Double1]
theorem SecondEncoder09Twice2 : doubledFactor (word 2093854692 0 0 0 0 0 0 0) 2 = (word 1235104685 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder09Double2,SecondEncoder09Double3]
theorem SecondEncoder09Twice4 : doubledFactor (word 1235104685 0 0 0 0 0 0 0) 2 = (word 39788576 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder09Double4,SecondEncoder09Double5]
theorem SecondEncoder09N2_0Even : (word 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200) + (word 1235104685 0 0 0 0 0 0 0) * (word 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909) = (word 460946131 1972541637 647535721 1269603773 1408067556 29752463 279596710 209479789) := by
  exact scalar_horner_cells 1235104685 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909 460946131 1972541637 647535721 1269603773 1408067556 29752463 279596710 209479789
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (928297122383890482) 460946131 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (998051971185181392) 1972541637 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1957475915911129206) 647535721 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (44229675394947182) 1269603773 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1681589332491697847) 1408067556 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1313068827911918150) 29752463 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (266765886403301972) 279596710 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2273946184632437865) 209479789 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_0Odd : (word 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927) + (word 1235104685 0 0 0 0 0 0 0) * (word 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409) = (word 1998080081 718942927 1927956240 1118066006 70906354 1519745604 1881921234 1761793875) := by
  exact scalar_horner_cells 1235104685 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409 1998080081 718942927 1927956240 1118066006 70906354 1519745604 1881921234 1761793875
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1609187667099930881) 1998080081 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1154492775623755951) 718942927 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (863147351231250222) 1927956240 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1416192108273184486) 1118066006 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (737744968793191338) 70906354 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2198188176966838596) 1519745604 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2126945435257076637) 1881921234 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1361427992415916092) 1761793875 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_0Join : (word 460946131 1972541637 647535721 1269603773 1408067556 29752463 279596710 209479789) + (word 1352872643 0 0 0 0 0 0 0) * (word 1998080081 718942927 1927956240 1118066006 70906354 1519745604 1881921234 1761793875) = (word 934438880 1551875343 2021838316 121771848 219255273 98586892 1080319791 1672825981) := by
  exact scalar_horner_cells 1352872643 460946131 1972541637 647535721 1269603773 1408067556 29752463 279596710 209479789 1998080081 718942927 1927956240 1118066006 70906354 1519745604 1881921234 1761793875 934438880 1551875343 2021838316 121771848 219255273 98586892 1080319791 1672825981
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2703147880569070214) 934438880 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (972638219789187698) 1551875343 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2608279254644678041) 2021838316 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1512600913855277631) 121771848 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (95927267949541178) 219255273 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2056022252000863835) 98586892 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2545999754038998172) 1080319791 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2383482736301941414) 1672825981 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_0 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) (word 1235104685 0 0 0 0 0 0 0) = (word 934438880 1551875343 2021838316 121771848 219255273 98586892 1080319791 1672825981) := by
  rw [natural_eval_four (n := 1),SecondEncoder09Double4,SecondEncoder09Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1352872643 0 0 0 0 0 0 0)*b) SecondEncoder09N2_0Even SecondEncoder09N2_0Odd) SecondEncoder09N2_0Join
theorem SecondEncoder09N2_4Even : (word 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626) + (word 1235104685 0 0 0 0 0 0 0) * (word 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860) = (word 1455254733 2102255487 924875982 1004883060 1062685336 1254087652 177684372 2036558980) := by
  exact scalar_horner_cells 1235104685 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860 1455254733 2102255487 924875982 1004883060 1062685336 1254087652 177684372 2036558980
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1762778570323665219) 1455254733 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2036345832009679874) 2102255487 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3021886225843207) 924875982 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1873668131413825018) 1004883060 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2470888060313834341) 1062685336 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (776174995145805261) 1254087652 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1151152802356252884) 177684372 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (257011527809318726) 2036558980 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_4Odd : (word 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811) + (word 1235104685 0 0 0 0 0 0 0) * (word 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635) = (word 1600436798 907884103 911497160 65592232 281137295 912205434 562927499 946801224) := by
  exact scalar_horner_cells 1235104685 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635 1600436798 907884103 911497160 65592232 281137295 912205434 562927499 946801224
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1554784658166468973) 1600436798 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2396052734711970750) 907884103 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2285385536516764597) 911497160 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1650107908078969563) 65592232 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (90559772222183755) 281137295 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2215427434195556211) 912205434 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (987137059869659057) 562927499 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (618315187786982786) 946801224 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_4Join : (word 1455254733 2102255487 924875982 1004883060 1062685336 1254087652 177684372 2036558980) + (word 1352872643 0 0 0 0 0 0 0) * (word 1600436798 907884103 911497160 65592232 281137295 912205434 562927499 946801224) = (word 1584003720 1265915434 420898295 261747402 1666225491 212650394 1135549129 1432333202) := by
  exact scalar_horner_cells 1352872643 1455254733 2102255487 924875982 1004883060 1062685336 1254087652 177684372 2036558980 1600436798 907884103 911497160 65592232 281137295 912205434 562927499 946801224 1584003720 1265915434 420898295 261747402 1666225491 212650394 1135549129 1432333202
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2165187162319971847) 1584003720 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1228251568065549716) 1265915434 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1233139572861069862) 420898295 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (88737937270992236) 261747402 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (380342956395206021) 1666225491 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1234097777708629714) 212650394 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (761569213567194229) 1135549129 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1280901476345074012) 1432333202 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_4 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) (word 1235104685 0 0 0 0 0 0 0) = (word 1584003720 1265915434 420898295 261747402 1666225491 212650394 1135549129 1432333202) := by
  rw [natural_eval_four (n := 1),SecondEncoder09Double4,SecondEncoder09Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1352872643 0 0 0 0 0 0 0)*b) SecondEncoder09N2_4Even SecondEncoder09N2_4Odd) SecondEncoder09N2_4Join
theorem SecondEncoder09N2_8Even : (word 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522) + (word 1235104685 0 0 0 0 0 0 0) * (word 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864) = (word 1001899380 1409019308 440356931 2145778607 120120674 438004019 537036464 237540059) := by
  exact scalar_horner_cells 1235104685 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864 1001899380 1409019308 440356931 2145778607 120120674 438004019 537036464 237540059
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2509758637397695766) 1001899380 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1465457524467513847) 1409019308 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (455431619262236409) 440356931 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (429798055713707412) 2145778607 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1554195337781292168) 120120674 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1394568364607039519) 438004019 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (147556294866899802) 537036464 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1317455123598245362) 237540059 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_8Odd : (word 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772) + (word 1235104685 0 0 0 0 0 0 0) * (word 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549) = (word 83545470 1882979564 2139657400 1306852496 358613309 680816861 576639657 1022684651) := by
  exact scalar_horner_cells 1235104685 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549 83545470 1882979564 2139657400 1306852496 358613309 680816861 576639657 1022684651
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (927428406889219852) 83545470 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2540378070003057698) 1882979564 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1448338105539331342) 2139657400 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (316465449365429572) 1306852496 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1836026253571408112) 358613309 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1389285567963134243) 680816861 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (135961712868770239) 576639657 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (364292336556472837) 1022684651 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_8Join : (word 1001899380 1409019308 440356931 2145778607 120120674 438004019 537036464 237540059) + (word 1352872643 0 0 0 0 0 0 0) * (word 83545470 1882979564 2139657400 1306852496 358613309 680816861 576639657 1022684651) = (word 1027736120 437011563 1842642911 258534328 1993736794 125833012 1520702838 1715044258) := by
  exact scalar_horner_cells 1352872643 1001899380 1409019308 440356931 2145778607 120120674 438004019 537036464 237540059 83545470 1882979564 2139657400 1306852496 358613309 680816861 576639657 1022684651 1027736120 437011563 1842642911 258534328 1993736794 125833012 1520702838 1715044258
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (113026381811476590) 1027736120 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2547431540872686960) 437011563 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2894683962292865131) 1842642911 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1768004992420445535) 258534328 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (485158135281926361) 1993736794 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (921058506578037642) 125833012 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (780120017361239915) 1520702838 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1383562086991442652) 1715044258 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_8 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) (word 1235104685 0 0 0 0 0 0 0) = (word 1027736120 437011563 1842642911 258534328 1993736794 125833012 1520702838 1715044258) := by
  rw [natural_eval_four (n := 1),SecondEncoder09Double4,SecondEncoder09Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1352872643 0 0 0 0 0 0 0)*b) SecondEncoder09N2_8Even SecondEncoder09N2_8Odd) SecondEncoder09N2_8Join
theorem SecondEncoder09N2_12Even : (word 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325) + (word 1235104685 0 0 0 0 0 0 0) * (word 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738) = (word 1736280095 1875125871 989843160 2060253582 503889853 1709585849 793829547 851211875) := by
  exact scalar_horner_cells 1235104685 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738 1736280095 1875125871 989843160 2060253582 503889853 1709585849 793829547 851211875
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (952127957995897205) 1736280095 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (974623817852192778) 1875125871 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1475133003029961611) 989843160 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (164283626337184610) 2060253582 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2024732917453170692) 503889853 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (221732496478221482) 1709585849 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2333446656358137325) 793829547 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2199464219671286855) 851211875 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_12Odd : (word 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223) + (word 1235104685 0 0 0 0 0 0 0) * (word 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288) = (word 1360313471 678250543 2102623970 972192890 1800736692 587250482 1180105128 854818342) := by
  exact scalar_horner_cells 1235104685 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288 1360313471 678250543 2102623970 972192890 1800736692 587250482 1180105128 854818342
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1294667958846853427) 1360313471 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (700196475530778167) 678250543 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (521222617128762488) 2102623970 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1059283843574125156) 972192890 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (499640337455048506) 1800736692 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2007881920448683842) 587250482 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1705325769661736999) 1180105128 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2389046058159459503) 854818342 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_12Join : (word 1736280095 1875125871 989843160 2060253582 503889853 1709585849 793829547 851211875) + (word 1352872643 0 0 0 0 0 0 0) * (word 1360313471 678250543 2102623970 972192890 1800736692 587250482 1180105128 854818342) = (word 520831292 1384130700 960205395 16846351 2023565 451389087 1654384211 1663311476) := by
  exact scalar_horner_cells 1352872643 1736280095 1875125871 989843160 2060253582 503889853 1709585849 793829547 851211875 1360313471 678250543 2102623970 972192890 1800736692 587250482 1180105128 854818342 520831292 1384130700 960205395 16846351 2023565 451389087 1654384211 1663311476
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1840330882556553948) 520831292 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (917586606599721020) 1384130700 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2844582448518895870) 960205395 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1315253166660361852) 16846351 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2436167408357006809) 2023565 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (794475113395949775) 451389087 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1596531944329042851) 1654384211 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1156460350477629781) 1663311476 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_12 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) (word 1235104685 0 0 0 0 0 0 0) = (word 520831292 1384130700 960205395 16846351 2023565 451389087 1654384211 1663311476) := by
  rw [natural_eval_four (n := 1),SecondEncoder09Double4,SecondEncoder09Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1352872643 0 0 0 0 0 0 0)*b) SecondEncoder09N2_12Even SecondEncoder09N2_12Odd) SecondEncoder09N2_12Join
theorem SecondEncoder09N1_0Even : (word 934438880 1551875343 2021838316 121771848 219255273 98586892 1080319791 1672825981) + (word 2093854692 0 0 0 0 0 0 0) * (word 1584003720 1265915434 420898295 261747402 1666225491 212650394 1135549129 1432333202) = (word 458154797 943137778 57309705 2085527138 1060566278 37873063 1285228185 1113245509) := by
  exact scalar_horner_cells 2093854692 934438880 1551875343 2021838316 121771848 219255273 98586892 1080319791 1672825981 1584003720 1265915434 420898295 261747402 1666225491 212650394 1135549129 1432333202 458154797 943137778 57309705 2085527138 1060566278 37873063 1285228185 1113245509
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3316673622201893120) 458154797 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2650642972707991671) 943137778 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (881299871862388456) 57309705 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (548061025918282032) 2085527138 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3488834062479609045) 1060566278 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (445259025331135540) 37873063 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2377674872833483059) 1285228185 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2999097597187909765) 1113245509 2147483647).mpr (by norm_num))
theorem SecondEncoder09N1_0Odd : (word 1027736120 437011563 1842642911 258534328 1993736794 125833012 1520702838 1715044258) + (word 2093854692 0 0 0 0 0 0 0) * (word 520831292 1384130700 960205395 16846351 2023565 451389087 1654384211 1663311476) = (word 3205514 1215614722 942554266 871584964 1256029717 1682295603 1150054579 1455700104) := by
  exact scalar_horner_cells 2093854692 1027736120 437011563 1842642911 258534328 1993736794 125833012 1520702838 1715044258 520831292 1384130700 960205395 16846351 2023565 451389087 1654384211 1663311476 3205514 1215614722 942554266 871584964 1256029717 1682295603 1150054579 1455700104
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1090545045522358184) 3205514 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2898168560973255963) 1215614722 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2010530573447106251) 942554266 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (35273811342963220) 871584964 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4237053063553774) 1256029717 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (945143157858379216) 1682295603 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3464040144093770850) 1150054579 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3482732539995089650) 1455700104 2147483647).mpr (by norm_num))
theorem SecondEncoder09N1_0Join : (word 458154797 943137778 57309705 2085527138 1060566278 37873063 1285228185 1113245509) + (word 191014081 0 0 0 0 0 0 0) * (word 3205514 1215614722 942554266 871584964 1256029717 1682295603 1150054579 1455700104) = (word 1789113850 135945456 1393301262 1823869082 1185624482 1417546000 1313705725 1682456722) := by
  exact scalar_horner_cells 191014081 458154797 943137778 57309705 2085527138 1060566278 37873063 1285228185 1113245509 3205514 1215614722 942554266 871584964 1256029717 1682295603 1150054579 1455700104 1789113850 135945456 1393301262 1823869082 1185624482 1417546000 1313705725 1682456722
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (612298768997431) 1789113850 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (232199529916038260) 135945456 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (180041136969929251) 1393301262 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (166485002997405222) 1823869082 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (239919363162011355) 1185624482 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (321342148615258906) 1417546000 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (219676619792755084) 1313705725 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (278059218690409933) 1682456722 2147483647).mpr (by norm_num))
theorem SecondEncoder09N1_0 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) (word 2093854692 0 0 0 0 0 0 0) = (word 1789113850 135945456 1393301262 1823869082 1185624482 1417546000 1313705725 1682456722) := by
  rw [natural_eval_four (n := 4),SecondEncoder09Double2,SecondEncoder09Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+0) = 0+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder09N2_0]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+1) = 4+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder09N2_4]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+2) = 8+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder09N2_8]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+3) = 12+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder09N2_12]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 191014081 0 0 0 0 0 0 0)*b) SecondEncoder09N1_0Even SecondEncoder09N1_0Odd) SecondEncoder09N1_0Join
theorem SecondEncoder09N2_1Even : (word 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410) + (word 1235104685 0 0 0 0 0 0 0) * (word 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958) = (word 1286567195 1627403396 145321344 1307381464 286285232 1242785648 1843962510 827988733) := by
  exact scalar_horner_cells 1235104685 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958 1286567195 1627403396 145321344 1307381464 286285232 1242785648 1843962510 827988733
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1531883479924131146) 1286567195 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (831272014935075208) 1627403396 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1415248256025328619) 145321344 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1286373754178949790) 1307381464 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (924548857007115549) 286285232 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1577307827075806519) 1242785648 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1010291929912316990) 1843962510 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (424165776020486640) 827988733 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_1Odd : (word 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642) + (word 1235104685 0 0 0 0 0 0 0) * (word 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752) = (word 299449992 1845340491 999366585 440850378 2088193528 2057098561 1474353341 1209386219) := by
  exact scalar_horner_cells 1235104685 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752 299449992 1845340491 999366585 440850378 2088193528 2057098561 1474353341 1209386219
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (724913571694799981) 299449992 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1701598687903552336) 1845340491 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (401583946261574344) 999366585 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2426514989493611196) 440850378 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1854269856879209664) 2088193528 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1679883597617334987) 2057098561 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1159375308083887447) 1474353341 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2132152266384730762) 1209386219 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_1Join : (word 1286567195 1627403396 145321344 1307381464 286285232 1242785648 1843962510 827988733) + (word 1352872643 0 0 0 0 0 0 0) * (word 299449992 1845340491 999366585 440850378 2088193528 2057098561 1474353341 1209386219) = (word 792145794 877958425 1756913580 1043638583 545026973 919724948 271988522 1500480352) := by
  exact scalar_horner_cells 1352872643 1286567195 1627403396 145321344 1307381464 286285232 1242785648 1843962510 827988733 299449992 1845340491 999366585 440850378 2088193528 2057098561 1474353341 1209386219 792145794 877958425 1756913580 1043638583 545026973 919724948 271988522 1500480352
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (405117703409936051) 792145794 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2496510668921491109) 877958425 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1352015713320155499) 1756913580 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (596414417359790518) 1043638583 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2825059897607139736) 545026973 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2782992368374352371) 919724948 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1994612302998512773) 271988522 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1636145531334295550) 1500480352 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_1 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) (word 1235104685 0 0 0 0 0 0 0) = (word 792145794 877958425 1756913580 1043638583 545026973 919724948 271988522 1500480352) := by
  rw [natural_eval_four (n := 1),SecondEncoder09Double4,SecondEncoder09Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1352872643 0 0 0 0 0 0 0)*b) SecondEncoder09N2_1Even SecondEncoder09N2_1Odd) SecondEncoder09N2_1Join
theorem SecondEncoder09N2_5Even : (word 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055) + (word 1235104685 0 0 0 0 0 0 0) * (word 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331) = (word 1040779212 409372237 987641733 936436492 2138548442 1252059384 690279064 1480084129) := by
  exact scalar_horner_cells 1235104685 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331 1040779212 409372237 987641733 936436492 2138548442 1252059384 690279064 1480084129
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1686912351379835931) 1040779212 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (626448472324921131) 409372237 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (907223133590651457) 987641733 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1559750258169623003) 936436492 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1397574585715346302) 2138548442 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (83150007570667517) 1252059384 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1917773693554669713) 690279064 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2147203966652349790) 1480084129 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_5Odd : (word 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285) + (word 1235104685 0 0 0 0 0 0 0) * (word 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097) = (word 372572815 2106436632 1526273920 1156976567 973870194 1542352656 578371236 226304877) := by
  exact scalar_horner_cells 1235104685 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097 372572815 2106436632 1526273920 1156976567 973870194 1542352656 578371236 226304877
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1952630586938145846) 372572815 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1046319670615023540) 2106436632 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1152961644213096061) 1526273920 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2057587017018640060) 1156976567 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (237360904620312442) 973870194 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (611296750115154113) 1542352656 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1313745483377837447) 578371236 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2638339350982728730) 226304877 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_5Join : (word 1040779212 409372237 987641733 936436492 2138548442 1252059384 690279064 1480084129) + (word 1352872643 0 0 0 0 0 0 0) * (word 372572815 2106436632 1526273920 1156976567 973870194 1542352656 578371236 226304877) = (word 1643403938 1229843544 1560398333 726093813 1540427487 1409998249 1373588668 911997313) := by
  exact scalar_horner_cells 1352872643 1040779212 409372237 987641733 936436492 2138548442 1252059384 690279064 1480084129 372572815 2106436632 1526273920 1156976567 973870194 1542352656 578371236 226304877 1643403938 1229843544 1560398333 726093813 1540427487 1409998249 1373588668 911997313
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (504043569979779257) 1643403938 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2849740494055230613) 1229843544 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2064854233080012293) 1560398333 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1565241947022793073) 726093813 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1317522345434251184) 1540427487 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2086606715412849192) 1409998249 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (782462623372775812) 1373588668 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (306161678550864040) 911997313 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_5 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) (word 1235104685 0 0 0 0 0 0 0) = (word 1643403938 1229843544 1560398333 726093813 1540427487 1409998249 1373588668 911997313) := by
  rw [natural_eval_four (n := 1),SecondEncoder09Double4,SecondEncoder09Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1352872643 0 0 0 0 0 0 0)*b) SecondEncoder09N2_5Even SecondEncoder09N2_5Odd) SecondEncoder09N2_5Join
theorem SecondEncoder09N2_9Even : (word 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041) + (word 1235104685 0 0 0 0 0 0 0) * (word 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747) = (word 1910712202 1333792988 1459495153 775498495 2102286648 1618162246 237294586 944132034) := by
  exact scalar_horner_cells 1235104685 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747 1910712202 1333792988 1459495153 775498495 2102286648 1618162246 237294586 944132034
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1135485119883054116) 1910712202 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (617083720119053341) 1333792988 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2391659917877206245) 1459495153 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (834851164948083091) 775498495 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1334837349875565114) 2102286648 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (708380465782446519) 1618162246 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1610225181261004143) 237294586 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1941303884729582736) 944132034 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_9Odd : (word 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742) + (word 1235104685 0 0 0 0 0 0 0) * (word 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285) = (word 1742490875 566996157 225665005 79725024 1397734342 61137224 1274077545 759980596) := by
  exact scalar_horner_cells 1235104685 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285 1742490875 566996157 225665005 79725024 1397734342 61137224 1274077545 759980596
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2312775477936982757) 1742490875 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2106759575139139429) 566996157 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (410341839066871928) 225665005 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (321997514189345743) 79725024 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2445397861403206394) 1397734342 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1588620561440640336) 61137224 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2519387138299236071) 1274077545 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2207938948112844967) 759980596 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_9Join : (word 1910712202 1333792988 1459495153 775498495 2102286648 1618162246 237294586 944132034) + (word 1352872643 0 0 0 0 0 0 0) * (word 1742490875 566996157 225665005 79725024 1397734342 61137224 1274077545 759980596) = (word 1257893011 1996681614 1258077870 450377939 692394746 1311673940 2019125427 138986491) := by
  exact scalar_horner_cells 1352872643 1910712202 1333792988 1459495153 775498495 2102286648 1618162246 237294586 944132034 1742490875 566996157 225665005 79725024 1397734342 61137224 1274077545 759980596 1257893011 1996681614 1258077870 450377939 692394746 1311673940 2019125427 138986491
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2357368237375344827) 1257893011 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (767073590825225939) 1996681614 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (305296013206453368) 1258077870 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (107857804707616927) 450377939 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1890956555575692554) 692394746 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (82710879436725278) 1311673940 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1723664655928396021) 2019125427 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1028156958483367262) 138986491 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_9 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) (word 1235104685 0 0 0 0 0 0 0) = (word 1257893011 1996681614 1258077870 450377939 692394746 1311673940 2019125427 138986491) := by
  rw [natural_eval_four (n := 1),SecondEncoder09Double4,SecondEncoder09Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1352872643 0 0 0 0 0 0 0)*b) SecondEncoder09N2_9Even SecondEncoder09N2_9Odd) SecondEncoder09N2_9Join
theorem SecondEncoder09N2_13Even : (word 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509) + (word 1235104685 0 0 0 0 0 0 0) * (word 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963) = (word 39802178 1831104385 187719594 955084831 1964285587 322466543 1652505677 908614450) := by
  exact scalar_horner_cells 1235104685 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963 39802178 1831104385 187719594 955084831 1964285587 322466543 1652505677 908614450
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2418562257999784483) 39802178 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2265738797960488100) 1831104385 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2057159366155919507) 187719594 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2340144932892292425) 955084831 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2342142763708101045) 1964285587 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (818294864440597823) 322466543 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (400690067584067921) 1652505677 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2006793107906313164) 908614450 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_13Odd : (word 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964) + (word 1235104685 0 0 0 0 0 0 0) * (word 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140) = (word 114493267 1009981646 130727390 1276355441 657843719 1565773793 1652733765 1298568735) := by
  exact scalar_horner_cells 1235104685 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140 114493267 1009981646 130727390 1276355441 657843719 1565773793 1652733765 1298568735
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (469272402296874444) 114493267 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (698409241187228108) 1009981646 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1465426833500422652) 130727390 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1375752034273482002) 1276355441 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2528840564708042710) 657843719 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1464210332694083789) 1565773793 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (294987325443847284) 1652733765 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1393967729323923864) 1298568735 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_13Join : (word 39802178 1831104385 187719594 955084831 1964285587 322466543 1652505677 908614450) + (word 1352872643 0 0 0 0 0 0 0) * (word 114493267 1009981646 130727390 1276355441 657843719 1565773793 1652733765 1298568735) = (word 179419007 335495390 1559691699 313476743 423158237 1874337020 1926929390 723423224) := by
  exact scalar_horner_cells 1352872643 39802178 1831104385 187719594 955084831 1964285587 322466543 1652505677 908614450 114493267 1009981646 130727390 1276355441 657843719 1565773793 1652733765 1298568735 179419007 335495390 1559691699 313476743 423158237 1874337020 1926929390 723423224
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (154894808771796859) 179419007 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1366376540636614763) 335495390 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (176857509809511364) 1559691699 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1726746359828185394) 313476743 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (889978772768764904) 423158237 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2118292529998511442) 1874337020 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2235938298483396572) 1926929390 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1756798117545231055) 723423224 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_13 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) (word 1235104685 0 0 0 0 0 0 0) = (word 179419007 335495390 1559691699 313476743 423158237 1874337020 1926929390 723423224) := by
  rw [natural_eval_four (n := 1),SecondEncoder09Double4,SecondEncoder09Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1352872643 0 0 0 0 0 0 0)*b) SecondEncoder09N2_13Even SecondEncoder09N2_13Odd) SecondEncoder09N2_13Join
theorem SecondEncoder09N1_1Even : (word 792145794 877958425 1756913580 1043638583 545026973 919724948 271988522 1500480352) + (word 2093854692 0 0 0 0 0 0 0) * (word 1643403938 1229843544 1560398333 726093813 1540427487 1409998249 1373588668 911997313) = (word 1644742027 1815905270 497838170 1724119951 368129183 743205048 1928000786 540433658) := by
  exact scalar_horner_cells 2093854692 792145794 877958425 1756913580 1043638583 545026973 919724948 271988522 1500480352 1643403938 1229843544 1560398333 726093813 1540427487 1409998249 1373588668 911997313 1644742027 1815905270 497838170 1724119951 368129183 743205048 1928000786 540433658
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3441049047224722890) 1644742027 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2575113675908266873) 1815905270 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3267247372697942016) 497838170 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1520334938225859179) 1724119951 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3225431321885745977) 368129183 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2952331450300159256) 743205048 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2876095077641818778) 1928000786 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1909589854416922948) 540433658 2147483647).mpr (by norm_num))
theorem SecondEncoder09N1_1Odd : (word 1257893011 1996681614 1258077870 450377939 692394746 1311673940 2019125427 138986491) + (word 2093854692 0 0 0 0 0 0 0) * (word 179419007 335495390 1559691699 313476743 423158237 1874337020 1926929390 723423224) = (word 1288799172 1358291558 1545554968 8135878 82114911 1555203388 1228296620 1737386630) := by
  exact scalar_horner_cells 2093854692 1257893011 1996681614 1258077870 450377939 692394746 1311673940 2019125427 138986491 179419007 335495390 1559691699 313476743 423158237 1874337020 1926929390 723423224 1288799172 1358291558 1545554968 8135878 82114911 1555203388 1228296620 1737386630
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (375677330898823855) 1288799172 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (702478598492551494) 1358291558 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3265767783282679578) 1545554968 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (656374749613806095) 8135878 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (886031860693292750) 82114911 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3924589365027971780) 1555203388 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4034710146423323307) 1228296620 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1514743112013153499) 1737386630 2147483647).mpr (by norm_num))
theorem SecondEncoder09N1_1Join : (word 1644742027 1815905270 497838170 1724119951 368129183 743205048 1928000786 540433658) + (word 191014081 0 0 0 0 0 0 0) * (word 1288799172 1358291558 1545554968 8135878 82114911 1555203388 1228296620 1737386630) = (word 1749278955 249893064 1332073861 1640077226 35619912 158601830 529256086 22318972) := by
  exact scalar_horner_cells 191014081 1644742027 1815905270 497838170 1724119951 368129183 743205048 1928000786 540433658 1288799172 1358291558 1545554968 8135878 82114911 1555203388 1228296620 1737386630 1749278955 249893064 1332073861 1640077226 35619912 158601830 529256086 22318972
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (246178791077882959) 1749278955 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (259452815497333468) 249893064 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (295222762345342578) 1332073861 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1554068983418069) 1640077226 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (15685104629190974) 35619912 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (297065746670111476) 158601830 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (234621951992707006) 529256086 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (331865311011570688) 22318972 2147483647).mpr (by norm_num))
theorem SecondEncoder09N1_1 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) (word 2093854692 0 0 0 0 0 0 0) = (word 1749278955 249893064 1332073861 1640077226 35619912 158601830 529256086 22318972) := by
  rw [natural_eval_four (n := 4),SecondEncoder09Double2,SecondEncoder09Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+0) = 1+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder09N2_1]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+1) = 5+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder09N2_5]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+2) = 9+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder09N2_9]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+3) = 13+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder09N2_13]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 191014081 0 0 0 0 0 0 0)*b) SecondEncoder09N1_1Even SecondEncoder09N1_1Odd) SecondEncoder09N1_1Join
theorem SecondEncoder09N2_2Even : (word 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473) + (word 1235104685 0 0 0 0 0 0 0) * (word 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432) = (word 1064130949 763786958 1580728970 1045320755 1071300156 1165652 279424632 2068789187) := by
  exact scalar_horner_cells 1235104685 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432 1064130949 763786958 1580728970 1045320755 1071300156 1165652 279424632 2068789187
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1496542341323015900) 1064130949 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2478976415437440761) 763786958 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2458809884804193642) 1580728970 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2191284688729690258) 1045320755 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (217292532597573996) 1071300156 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1590149157420472540) 1165652 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (792481464568038165) 279424632 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1311288946112197393) 2068789187 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_2Odd : (word 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874) + (word 1235104685 0 0 0 0 0 0 0) * (word 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147) = (word 1582612767 722313222 935268903 88650072 690393214 1005324359 692773144 1676594707) := by
  exact scalar_horner_cells 1235104685 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147 1582612767 722313222 935268903 88650072 690393214 1005324359 692773144 1676594707
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2136276128997415291) 1582612767 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2440547955742113063) 722313222 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (576861353159702903) 935268903 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2297891129686831546) 88650072 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (880268491934392687) 690393214 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1120887461448230365) 1005324359 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (792965391831303539) 692773144 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1591938962161624569) 1676594707 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_2Join : (word 1064130949 763786958 1580728970 1045320755 1071300156 1165652 279424632 2068789187) + (word 1352872643 0 0 0 0 0 0 0) * (word 1582612767 722313222 935268903 88650072 690393214 1005324359 692773144 1676594707) = (word 165593133 18477009 138539781 1705821628 446299123 1500438763 284378666 595824837) := by
  exact scalar_horner_cells 1352872643 1064130949 763786958 1580728970 1045320755 1071300156 1165652 279424632 2068789187 1582612767 722313222 935268903 88650072 690393214 1005324359 692773144 1676594707 165593133 18477009 138539781 1705821628 446299123 1500438763 284378666 595824837
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2141073518000964130) 165593133 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (977197798484772704) 18477009 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1265299714298049599) 138539781 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (119932258254101051) 1705821628 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (934014093204744758) 446299123 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1360075822633776489) 1500438763 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (937233834602124224) 284378666 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2268219114567689788) 595824837 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_2 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) (word 1235104685 0 0 0 0 0 0 0) = (word 165593133 18477009 138539781 1705821628 446299123 1500438763 284378666 595824837) := by
  rw [natural_eval_four (n := 1),SecondEncoder09Double4,SecondEncoder09Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1352872643 0 0 0 0 0 0 0)*b) SecondEncoder09N2_2Even SecondEncoder09N2_2Odd) SecondEncoder09N2_2Join
theorem SecondEncoder09N2_6Even : (word 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071) + (word 1235104685 0 0 0 0 0 0 0) * (word 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243) = (word 2038824925 371228866 1436588514 388786556 1796157781 1564514024 1112485275 1988381390) := by
  exact scalar_horner_cells 1235104685 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243 2038824925 371228866 1436588514 388786556 1796157781 1564514024 1112485275 1988381390
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1729634084961138123) 2038824925 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (522060207034141382) 371228866 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2159181122858299981) 1436588514 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (127530631753253022) 388786556 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (132233779113860478) 1796157781 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1456944326068166814) 1564514024 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1362643362284110789) 1112485275 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (993569148480032526) 1988381390 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_6Odd : (word 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363) + (word 1235104685 0 0 0 0 0 0 0) * (word 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641) = (word 286933208 99047880 2066197709 1429977397 1014740866 2076892986 7212489 747030977) := by
  exact scalar_horner_cells 1235104685 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641 286933208 99047880 2066197709 1429977397 1014740866 2076892986 7212489 747030977
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2503082000502540597) 286933208 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1667051597036928151) 99047880 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (798281967861729885) 2066197709 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (236504016151593705) 1429977397 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1664078950156712328) 1014740866 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2467573761768797364) 2076892986 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2624633034239175195) 7212489 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1902938932412520448) 747030977 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_6Join : (word 2038824925 371228866 1436588514 388786556 1796157781 1564514024 1112485275 1988381390) + (word 1352872643 0 0 0 0 0 0 0) * (word 286933208 99047880 2066197709 1429977397 1014740866 2076892986 7212489 747030977) = (word 1971178275 1928532778 1219892583 1615320695 1157877141 1481413899 739591333 377990712) := by
  exact scalar_horner_cells 1352872643 2038824925 371228866 1436588514 388786556 1796157781 1564514024 1112485275 1988381390 286933208 99047880 2066197709 1429977397 1014740866 2076892986 7212489 747030977 1971178275 1928532778 1219892583 1615320695 1157877141 1481413899 739591333 377990712
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (388184089510253669) 1971178275 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (133999167570375706) 1928532778 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2795302356971963401) 1219892583 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1934577300898436827) 1615320695 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1372815159141686619) 1157877141 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2809771704762496022) 1481413899 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (9757580168523702) 739591333 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1010637774245243601) 377990712 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_6 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) (word 1235104685 0 0 0 0 0 0 0) = (word 1971178275 1928532778 1219892583 1615320695 1157877141 1481413899 739591333 377990712) := by
  rw [natural_eval_four (n := 1),SecondEncoder09Double4,SecondEncoder09Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1352872643 0 0 0 0 0 0 0)*b) SecondEncoder09N2_6Even SecondEncoder09N2_6Odd) SecondEncoder09N2_6Join
theorem SecondEncoder09N2_10Even : (word 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547) + (word 1235104685 0 0 0 0 0 0 0) * (word 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058) = (word 1035496942 1547288012 1987387252 1628287481 1623501798 299836051 1537664540 1114585982) := by
  exact scalar_horner_cells 1235104685 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058 1035496942 1547288012 1987387252 1628287481 1623501798 299836051 1537664540 1114585982
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1330887885863773944) 1035496942 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2304006380740594331) 1547288012 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1998017614630115990) 1987387252 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (233892560271034851) 1628287481 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1701624646464038579) 1623501798 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1653445456530420431) 299836051 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (280861347550020172) 1537664540 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1783354141233364277) 1114585982 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_10Odd : (word 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010) + (word 1235104685 0 0 0 0 0 0 0) * (word 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762) = (word 1823723850 1561550644 1175898776 1267672679 1235336804 2130314169 316049091 2066814060) := by
  exact scalar_horner_cells 1235104685 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762 1823723850 1561550644 1175898776 1267672679 1235336804 2130314169 316049091 2066814060
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1139110948365529740) 1823723850 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1636503592081248387) 1561550644 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1543701526852018656) 1175898776 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1116927201217800105) 1267672679 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2610845256298173065) 1235336804 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1605710899797606557) 2130314169 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (123531576895653922) 316049091 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2506019701929458980) 2066814060 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_10Join : (word 1035496942 1547288012 1987387252 1628287481 1623501798 299836051 1537664540 1114585982) + (word 1352872643 0 0 0 0 0 0 0) * (word 1823723850 1561550644 1175898776 1267672679 1235336804 2130314169 316049091 2066814060) = (word 1344948275 592589182 2018688173 935780017 909587005 500384142 1701362567 1026465761) := by
  exact scalar_horner_cells 1352872643 1035496942 1547288012 1987387252 1628287481 1623501798 299836051 1537664540 1114585982 1823723850 1561550644 1175898776 1267672679 1235336804 2130314169 316049091 2066814060 1344948275 592589182 2018688173 935780017 909587005 500384142 1701362567 1026465761
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2467266106087132492) 1344948275 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2112579148473920104) 592589182 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1590841286974972220) 2018688173 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1714999689325908078) 935780017 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1671253368646154770) 909587005 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2882043760535214718) 500384142 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (427574170596582053) 1701362567 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2796136201056346562) 1026465761 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_10 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) (word 1235104685 0 0 0 0 0 0 0) = (word 1344948275 592589182 2018688173 935780017 909587005 500384142 1701362567 1026465761) := by
  rw [natural_eval_four (n := 1),SecondEncoder09Double4,SecondEncoder09Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1352872643 0 0 0 0 0 0 0)*b) SecondEncoder09N2_10Even SecondEncoder09N2_10Odd) SecondEncoder09N2_10Join
theorem SecondEncoder09N2_14Even : (word 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597) + (word 1235104685 0 0 0 0 0 0 0) * (word 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208) = (word 1489378188 156711022 6390026 90850495 302212492 89778643 2094644703 1170493709) := by
  exact scalar_horner_cells 1235104685 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208 1489378188 156711022 6390026 90850495 302212492 89778643 2094644703 1170493709
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1240669978740825601) 1489378188 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1263014529722807906) 156711022 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1933718574266162033) 6390026 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1769459577416155270) 90850495 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1799801200129804860) 302212492 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (195795054225962162) 89778643 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1992523608539005579) 2094644703 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1206408519659046077) 1170493709 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_14Odd : (word 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824) + (word 1235104685 0 0 0 0 0 0 0) * (word 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825) = (word 264599205 418959239 1134562907 391399350 116953405 1734428368 1378208420 1516168629) := by
  exact scalar_horner_cells 1235104685 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825 264599205 418959239 1134562907 391399350 116953405 1734428368 1378208420 1516168629
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1055947443553075567) 264599205 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1162313799096996619) 418959239 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1263562965811848886) 1134562907 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1732095969304051583) 391399350 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1309433930606213835) 116953405 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1186461306982692421) 1734428368 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1902784516084576709) 1378208420 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2286272424245326949) 1516168629 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_14Join : (word 1489378188 156711022 6390026 90850495 302212492 89778643 2094644703 1170493709) + (word 1352872643 0 0 0 0 0 0 0) * (word 264599205 418959239 1134562907 391399350 116953405 1734428368 1378208420 1516168629) = (word 307903257 169214647 77953016 1479728070 2079534869 467146085 1801681958 806890541) := by
  exact scalar_horner_cells 1352872643 1489378188 156711022 6390026 90850495 302212492 89778643 2094644703 1170493709 264599205 418959239 1134562907 391399350 116953405 1734428368 1378208420 1516168629 307903257 169214647 77953016 1479728070 2079534869 467146085 1801681958 806890541
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (357969027293427003) 307903257 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (566798493131909699) 169214647 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1534919118649243227) 77953016 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (529513473193832545) 1479728070 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (158223062432411907) 2079534869 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2346460690400115267) 467146085 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1864540469864898763) 1801681958 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2051183061519410156) 806890541 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_14 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) (word 1235104685 0 0 0 0 0 0 0) = (word 307903257 169214647 77953016 1479728070 2079534869 467146085 1801681958 806890541) := by
  rw [natural_eval_four (n := 1),SecondEncoder09Double4,SecondEncoder09Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1352872643 0 0 0 0 0 0 0)*b) SecondEncoder09N2_14Even SecondEncoder09N2_14Odd) SecondEncoder09N2_14Join
theorem SecondEncoder09N1_2Even : (word 165593133 18477009 138539781 1705821628 446299123 1500438763 284378666 595824837) + (word 2093854692 0 0 0 0 0 0 0) * (word 1971178275 1928532778 1219892583 1615320695 1157877141 1481413899 739591333 377990712) = (word 1029325326 744941836 292464646 7237592 992052669 1533884439 1827513665 759343022) := by
  exact scalar_horner_cells 2093854692 165593133 18477009 138539781 1705821628 446299123 1500438763 284378666 595824837 1971178275 1928532778 1219892583 1615320695 1157877141 1481413899 739591333 377990712 1029325326 744941836 292464646 7237592 992052669 1533884439 1827513665 759343022
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4127360880042809433) 1029325326 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4038067405909571385) 744941836 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2554277808789089217) 292464646 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3382246818016272568) 7237592 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2424426484888694695) 992052669 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3101865444715602871) 1533884439 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1548596783048963102) 1827513665 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (791457626449445541) 759343022 2147483647).mpr (by norm_num))
theorem SecondEncoder09N1_2Odd : (word 1344948275 592589182 2018688173 935780017 909587005 500384142 1701362567 1026465761) + (word 2093854692 0 0 0 0 0 0 0) * (word 307903257 169214647 77953016 1479728070 2079534869 467146085 1801681958 806890541) = (word 1473702002 86523192 1859379498 1155265688 816332635 1240296849 1191458955 1943432846) := by
  exact scalar_horner_cells 2093854692 1344948275 592589182 2018688173 935780017 909587005 500384142 1701362567 1026465761 307903257 169214647 77953016 1479728070 2079534869 467146085 1801681958 806890541 1473702002 86523192 1859379498 1155265688 816332635 1240296849 1191458955 1943432846
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (644704680696480119) 1473702002 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (354310883168662906) 86523192 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (163222290325839245) 1859379498 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3098335563189384457) 1155265688 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4354243843542842353) 816332635 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (978136022427064962) 1240296849 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3772460222951409503) 1191458955 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1689511546229734133) 1943432846 2147483647).mpr (by norm_num))
theorem SecondEncoder09N1_2Join : (word 1029325326 744941836 292464646 7237592 992052669 1533884439 1827513665 759343022) + (word 191014081 0 0 0 0 0 0 0) * (word 1473702002 86523192 1859379498 1155265688 816332635 1240296849 1191458955 1943432846) = (word 213692820 786063097 1700392680 54734462 1622772283 1689458370 1339845004 1466477442) := by
  exact scalar_horner_cells 191014081 1029325326 744941836 292464646 7237592 992052669 1533884439 1827513665 759343022 1473702002 86523192 1859379498 1155265688 816332635 1240296849 1191458955 1943432846 213692820 786063097 1700392680 54734462 1622772283 1689458370 1339845004 1466477442
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (281497834609215488) 213692820 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (16527148750008388) 786063097 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (355167666333175984) 1700392680 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (220672013711390320) 54734462 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (155931029056886104) 1622772283 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (236914164312815208) 1689458370 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (227585439166059020) 1339845004 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (371223039823247548) 1466477442 2147483647).mpr (by norm_num))
theorem SecondEncoder09N1_2 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) (word 2093854692 0 0 0 0 0 0 0) = (word 213692820 786063097 1700392680 54734462 1622772283 1689458370 1339845004 1466477442) := by
  rw [natural_eval_four (n := 4),SecondEncoder09Double2,SecondEncoder09Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+0) = 2+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder09N2_2]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+1) = 6+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder09N2_6]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+2) = 10+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder09N2_10]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+3) = 14+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder09N2_14]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 191014081 0 0 0 0 0 0 0)*b) SecondEncoder09N1_2Even SecondEncoder09N1_2Odd) SecondEncoder09N1_2Join
theorem SecondEncoder09N2_3Even : (word 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197) + (word 1235104685 0 0 0 0 0 0 0) * (word 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545) = (word 1766320269 1888189821 369603821 2089663935 769325966 2102831827 430766639 1413541291) := by
  exact scalar_horner_cells 1235104685 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545 1766320269 1888189821 369603821 2089663935 769325966 2102831827 430766639 1413541291
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (933773902773816248) 1766320269 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2332882470548757759) 1888189821 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2436336999803157949) 369603821 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2557379197879351318) 2089663935 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (822675892588610771) 769325966 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1770574162095635248) 2102831827 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1325091146143474542) 430766639 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1195283113649106522) 1413541291 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_3Odd : (word 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592) + (word 1235104685 0 0 0 0 0 0 0) * (word 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735) = (word 1195745062 1941419084 927871609 1177452352 1377060137 1028189584 1853159561 632552408) := by
  exact scalar_horner_cells 1235104685 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735 1195745062 1941419084 927871609 1177452352 1377060137 1028189584 1853159561 632552408
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1523416675515177052) 1195745062 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (951426270066862591) 1941419084 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (366061957476068263) 927871609 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (161442680683061434) 1177452352 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2008407058299596289) 1377060137 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (221481661116921029) 1028189584 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1243412852592737724) 1853159561 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2245487922891511067) 632552408 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_3Join : (word 1766320269 1888189821 369603821 2089663935 769325966 2102831827 430766639 1413541291) + (word 1352872643 0 0 0 0 0 0 0) * (word 1195745062 1941419084 927871609 1177452352 1377060137 1028189584 1853159561 632552408) = (word 780005604 1274742245 307637287 952743443 899546464 1402304298 1780612258 634553025) := by
  exact scalar_horner_cells 1352872643 1766320269 1888189821 369603821 2089663935 769325966 2102831827 430766639 1413541291 1195745062 1941419084 927871609 1177452352 1377060137 1028189584 1853159561 632552408 780005604 1274742245 307637287 952743443 899546464 1402304298 1780612258 634553025
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1617690784148459135) 780005604 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2626492769229908833) 1274742245 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1255292116402096408) 307637287 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1592943077546470271) 952743443 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1862986987882458057) 899546464 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1391009562113982339) 1402304298 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2507088873621556362) 1780612258 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (855762849460515635) 634553025 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_3 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) (word 1235104685 0 0 0 0 0 0 0) = (word 780005604 1274742245 307637287 952743443 899546464 1402304298 1780612258 634553025) := by
  rw [natural_eval_four (n := 1),SecondEncoder09Double4,SecondEncoder09Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1352872643 0 0 0 0 0 0 0)*b) SecondEncoder09N2_3Even SecondEncoder09N2_3Odd) SecondEncoder09N2_3Join
theorem SecondEncoder09N2_7Even : (word 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856) + (word 1235104685 0 0 0 0 0 0 0) * (word 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086) = (word 433525882 1136304752 236148009 652708350 952718022 1544108171 222396056 1727852220) := by
  exact scalar_horner_cells 1235104685 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086 433525882 1136304752 236148009 652708350 952718022 1544108171 222396056 1727852220
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1671212136484071247) 433525882 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (903915785584635188) 1136304752 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (82950546126139135) 236148009 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2000697773818624497) 652708350 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (291817217974064729) 952718022 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1560603198479693789) 1544108171 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1028724383875856343) 222396056 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (950209370327435766) 1727852220 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_7Odd : (word 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752) + (word 1235104685 0 0 0 0 0 0 0) * (word 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067) = (word 1951701397 1214022343 1430769468 946505124 586139638 688183678 1163519380 1807267108) := by
  exact scalar_horner_cells 1235104685 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067 1951701397 1214022343 1430769468 946505124 586139638 688183678 1163519380 1807267108
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1115403624531308086) 1951701397 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1771362603385370873) 1214022343 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2490426483230131162) 1430769468 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (704663402846066273) 946505124 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1160093782209515946) 586139638 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (913008308207323406) 688183678 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1141015024818356055) 1163519380 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1125704137073891647) 1807267108 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_7Join : (word 433525882 1136304752 236148009 652708350 952718022 1544108171 222396056 1727852220) + (word 1352872643 0 0 0 0 0 0 0) * (word 1951701397 1214022343 1430769468 946505124 586139638 688183678 1163519380 1807267108) = (word 1601133780 369635907 1932362918 1763434358 1914771285 38196198 142533068 1641593422) := by
  exact scalar_horner_cells 1352872643 433525882 1136304752 236148009 652708350 952718022 1544108171 222396056 1727852220 1951701397 1214022343 1430769468 946505124 586139638 688183678 1163519380 1807267108 1601133780 369635907 1932362918 1763434358 1914771285 38196198 142533068 1641593422
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2640403427739708153) 1601133780 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1642417616971767301) 369635907 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1935648871933011933) 1932362918 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1280500889371631082) 1763434358 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (792972282180841256) 1914771285 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (931024872869429125) 38196198 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1574093539024717396) 142533068 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2445002230734778664) 1641593422 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_7 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) (word 1235104685 0 0 0 0 0 0 0) = (word 1601133780 369635907 1932362918 1763434358 1914771285 38196198 142533068 1641593422) := by
  rw [natural_eval_four (n := 1),SecondEncoder09Double4,SecondEncoder09Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1352872643 0 0 0 0 0 0 0)*b) SecondEncoder09N2_7Even SecondEncoder09N2_7Odd) SecondEncoder09N2_7Join
theorem SecondEncoder09N2_11Even : (word 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563) + (word 1235104685 0 0 0 0 0 0 0) * (word 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138) = (word 1533918948 995855383 1410398463 564981964 2109850053 1341044021 2059382460 2016326795) := by
  exact scalar_horner_cells 1235104685 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138 1533918948 995855383 1410398463 564981964 2109850053 1341044021 2059382460 2016326795
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1654993954535263853) 1533918948 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1326297201442005897) 995855383 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (643250346725369711) 1410398463 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2360211689714655422) 564981964 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (739642358533605417) 2109850053 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1536592937386282736) 1341044021 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2494961428155329110) 2059382460 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2515978816205724093) 2016326795 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_11Odd : (word 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091) + (word 1235104685 0 0 0 0 0 0 0) * (word 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183) = (word 1338301066 1809538757 145373864 1706635906 1334188334 113340474 559552053 207890179) := by
  exact scalar_horner_cells 1235104685 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183 1338301066 1809538757 145373864 1706635906 1334188334 113340474 559552053 207890179
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1719959039070687046) 1338301066 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (571776540107122510) 1809538757 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (448266853311650304) 145373864 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2083418660271398411) 1706635906 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (98562645963687110) 1334188334 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2238260145251525821) 113340474 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (540811254891504708) 559552053 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (162307804238111446) 207890179 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_11Join : (word 1533918948 995855383 1410398463 564981964 2109850053 1341044021 2059382460 2016326795) + (word 1352872643 0 0 0 0 0 0 0) * (word 1338301066 1809538757 145373864 1706635906 1334188334 113340474 559552053 207890179) = (word 154003178 1733875074 194897879 1383546769 1546985434 1449265290 1131857647 1187931818) := by
  exact scalar_horner_cells 1352872643 1533918948 995855383 1410398463 564981964 2109850053 1341044021 2059382460 2016326795 1338301066 1809538757 145373864 1706635906 1334188334 113340474 559552053 207890179 154003178 1733875074 194897879 1383546769 1546985434 1449265290 1131857647 1187931818
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1810550901823056386) 154003178 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2448075481789380134) 1733875074 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (196672325023201015) 194897879 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2308861029353901522) 1383546769 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1804986899788196815) 1546985434 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (153335227960296803) 1449265290 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (757002666897568539) 1131857647 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (281248937933799892) 1187931818 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_11 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) (word 1235104685 0 0 0 0 0 0 0) = (word 154003178 1733875074 194897879 1383546769 1546985434 1449265290 1131857647 1187931818) := by
  rw [natural_eval_four (n := 1),SecondEncoder09Double4,SecondEncoder09Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1352872643 0 0 0 0 0 0 0)*b) SecondEncoder09N2_11Even SecondEncoder09N2_11Odd) SecondEncoder09N2_11Join
theorem SecondEncoder09N2_15Even : (word 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518) + (word 1235104685 0 0 0 0 0 0 0) * (word 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376) = (word 1092660119 1946810196 883386000 76572801 55975866 2127100367 337837783 1235987951) := by
  exact scalar_horner_cells 1235104685 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376 1092660119 1946810196 883386000 76572801 55975866 2127100367 337837783 1235987951
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2190448761440082049) 1092660119 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2286367994140710957) 1946810196 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2006934227621463672) 883386000 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1123547778293767936) 76572801 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2571240844157279200) 55975866 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1296700147011116540) 2127100367 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1808846096343916277) 337837783 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (116526417439602078) 1235987951 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_15Odd : (word 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715) + (word 1235104685 0 0 0 0 0 0 0) * (word 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641) = (word 655276638 1334003310 557770519 1310187362 1605692961 1042072863 295969970 2300375) := by
  exact scalar_horner_cells 1235104685 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641 655276638 1334003310 557770519 1310187362 1605692961 1042072863 295969970 2300375
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (39805267909797122) 655276638 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2534906433592864381) 1334003310 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1942987417033188753) 557770519 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2365854261724411789) 1310187362 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (392657503739899467) 1605692961 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (270948480935497909) 1042072863 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1451582773245118211) 295969970 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1417534144850356800) 2300375 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_15Join : (word 1092660119 1946810196 883386000 76572801 55975866 2127100367 337837783 1235987951) + (word 1352872643 0 0 0 0 0 0 0) * (word 655276638 1334003310 557770519 1310187362 1605692961 1042072863 295969970 2300375) = (word 70516203 317425112 961191629 922300707 1811419149 1192319717 466144098 1668249499) := by
  exact scalar_horner_cells 1352872643 1092660119 1946810196 883386000 76572801 55975866 2127100367 337837783 1235987951 655276638 1334003310 557770519 1310187362 1605692961 1042072863 295969970 2300375 70516203 317425112 961191629 922300707 1811419149 1192319717 466144098 1668249499
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (886505838239874353) 70516203 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1804736585717258526) 317425112 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (754592477110397717) 961191629 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1772516639330710567) 922300707 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2172298080050541789) 1811419149 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1409791870492487276) 1192319717 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (400409675900368493) 466144098 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3112115642129076) 1668249499 2147483647).mpr (by norm_num))
theorem SecondEncoder09N2_15 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) (word 1235104685 0 0 0 0 0 0 0) = (word 70516203 317425112 961191629 922300707 1811419149 1192319717 466144098 1668249499) := by
  rw [natural_eval_four (n := 1),SecondEncoder09Double4,SecondEncoder09Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1352872643 0 0 0 0 0 0 0)*b) SecondEncoder09N2_15Even SecondEncoder09N2_15Odd) SecondEncoder09N2_15Join
theorem SecondEncoder09N1_3Even : (word 780005604 1274742245 307637287 952743443 899546464 1402304298 1780612258 634553025) + (word 2093854692 0 0 0 0 0 0 0) * (word 1601133780 369635907 1932362918 1763434358 1914771285 38196198 142533068 1641593422) = (word 821217057 1321594537 1439233964 1666731193 1147294851 1592438745 1612848114 1242624580) := by
  exact scalar_horner_cells 2093854692 780005604 1274742245 307637287 952743443 899546464 1402304298 1780612258 634553025 1601133780 369635907 1932362918 1763434358 1914771285 38196198 142533068 1641593422 821217057 1321594537 1439233964 1666731193 1147294851 1592438745 1612848114 1242624580
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3352541478552701364) 821217057 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (773963879478367889) 1321594537 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4046087162808748543) 1439233964 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3692375305485051179) 1666731193 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4009252840103665684) 1147294851 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (79977289801165314) 1592438745 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (298443534977567314) 1612848114 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3437258089645589049) 1242624580 2147483647).mpr (by norm_num))
theorem SecondEncoder09N1_3Odd : (word 154003178 1733875074 194897879 1383546769 1546985434 1449265290 1131857647 1187931818) + (word 2093854692 0 0 0 0 0 0 0) * (word 70516203 317425112 961191629 922300707 1811419149 1192319717 466144098 1668249499) = (word 2136461372 570770112 1118229374 597601787 667622819 2040892160 904205058 1156228798) := by
  exact scalar_horner_cells 2093854692 154003178 1733875074 194897879 1383546769 1546985434 1449265290 1131857647 1187931818 70516203 317425112 961191629 922300707 1811419149 1192319717 466144098 1668249499 2136461372 570770112 1118229374 597601787 667622819 2040892160 904205058 1156228798
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (147650682667577654) 2136461372 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (664642061853700578) 570770112 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2012595602487671147) 1118229374 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1931163664170414013) 597601787 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3792848485859282542) 667622819 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2496544235253827454) 2040892160 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (976038007877265463) 904205058 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3493072042095731126) 1156228798 2147483647).mpr (by norm_num))
theorem SecondEncoder09N1_3Join : (word 821217057 1321594537 1439233964 1666731193 1147294851 1592438745 1612848114 1242624580) + (word 191014081 0 0 0 0 0 0 0) * (word 2136461372 570770112 1118229374 597601787 667622819 2040892160 904205058 1156228798) = (word 1238950758 604433655 1530189147 1269782846 1081096109 1654027293 596766936 380085811) := by
  exact scalar_horner_cells 191014081 821217057 1321594537 1439233964 1666731193 1147294851 1592438745 1612848114 1242624580 2136461372 570770112 1118229374 597601787 667622819 2040892160 904205058 1156228798 1238950758 604433655 1530189147 1269782846 1081096109 1654027293 596766936 380085811
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (408094206385796189) 1238950758 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (109025129727541609) 604433655 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (213597557661049258) 1530189147 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (114150357814493940) 1269782846 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (127525360373209190) 1081096109 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (389839141954943705) 1654027293 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (172715899802269812) 596766936 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (220855982518329218) 380085811 2147483647).mpr (by norm_num))
theorem SecondEncoder09N1_3 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) (word 2093854692 0 0 0 0 0 0 0) = (word 1238950758 604433655 1530189147 1269782846 1081096109 1654027293 596766936 380085811) := by
  rw [natural_eval_four (n := 4),SecondEncoder09Double2,SecondEncoder09Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+0) = 3+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder09N2_3]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+1) = 7+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder09N2_7]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+2) = 11+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder09N2_11]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+3) = 15+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder09N2_15]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 191014081 0 0 0 0 0 0 0)*b) SecondEncoder09N1_3Even SecondEncoder09N1_3Odd) SecondEncoder09N1_3Join
theorem SecondEncoder09N0_0Even : (word 1789113850 135945456 1393301262 1823869082 1185624482 1417546000 1313705725 1682456722) + (word 1248188164 0 0 0 0 0 0 0) * (word 1749278955 249893064 1332073861 1640077226 35619912 158601830 529256086 22318972) = (word 1961478499 475455368 1955933005 1023401961 1223009195 964598979 645967891 1657640043) := by
  exact scalar_horner_cells 1248188164 1789113850 135945456 1393301262 1823869082 1185624482 1417546000 1313705725 1682456722 1749278955 249893064 1332073861 1640077226 35619912 158601830 529256086 22318972 1961478499 475455368 1955933005 1023401961 1223009195 964598979 645967891 1657640043
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2183429288954402470) 1961478499 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (311913564886439952) 475455368 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1662678828267282466) 1955933005 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2047124983363022146) 1023401961 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (44460353746746050) 1223009195 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (197964928412286120) 964598979 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (660611183583871829) 645967891 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (27858278365504130) 1657640043 2147483647).mpr (by norm_num))
theorem SecondEncoder09N0_0Odd : (word 213692820 786063097 1700392680 54734462 1622772283 1689458370 1339845004 1466477442) + (word 1248188164 0 0 0 0 0 0 0) * (word 1238950758 604433655 1530189147 1269782846 1081096109 1654027293 596766936 380085811) = (word 960826835 140324560 1632030099 1130839181 1072814314 894414251 2035171601 1541802939) := by
  exact scalar_horner_cells 1248188164 213692820 786063097 1700392680 54734462 1622772283 1689458370 1339845004 1466477442 1238950758 604433655 1530189147 1269782846 1081096109 1654027293 596766936 380085811 960826835 140324560 1632030099 1130839181 1072814314 894414251 2035171601 1541802939
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1546443672128121132) 960826835 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (754446934880322517) 140324560 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1909963983667048788) 1632030099 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1584927919282169206) 1130839181 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1349411369023026159) 1072814314 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2064537291745018422) 894414251 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (744877427521590508) 2035171601 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (474418612061018446) 1541802939 2147483647).mpr (by norm_num))
theorem SecondEncoder09N0_0Join : (word 1961478499 475455368 1955933005 1023401961 1223009195 964598979 645967891 1657640043) + (word 838570854 0 0 0 0 0 0 0) * (word 960826835 140324560 1632030099 1130839181 1072814314 894414251 2035171601 1541802939) = (word 1956344604 747442863 921946222 1433925204 859222483 1316046851 655671270 141447514) := by
  exact scalar_horner_cells 838570854 1961478499 475455368 1955933005 1023401961 1223009195 964598979 645967891 1657640043 960826835 140324560 1632030099 1130839181 1072814314 894414251 2035171601 1541802939 1956344604 747442863 921946222 1433925204 859222483 1316046851 655671270 141447514
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (805721381533545589) 1956344604 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (117672086591829608) 747442863 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1368572875828067551) 921946222 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (948288778771232535) 1433925204 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (899630816697413351) 859222483 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (750029723255439333) 1316046851 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1706635588133085145) 655671270 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1292911008914579949) 141447514 2147483647).mpr (by norm_num))
theorem SecondEncoder09N0_0 : naturalEval (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) (word 1248188164 0 0 0 0 0 0 0) = (word 1956344604 747442863 921946222 1433925204 859222483 1316046851 655671270 141447514) := by
  rw [natural_eval_four (n := 16),SecondEncoder09Double0,SecondEncoder09Twice0]
  have hl0 : laneCoefficients 16 0 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+0) = 0+4*j.val
    omega
  rw [hl0]
  rw [SecondEncoder09N1_0]
  have hl1 : laneCoefficients 16 1 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+1) = 1+4*j.val
    omega
  rw [hl1]
  rw [SecondEncoder09N1_1]
  have hl2 : laneCoefficients 16 2 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+2) = 2+4*j.val
    omega
  rw [hl2]
  rw [SecondEncoder09N1_2]
  have hl3 : laneCoefficients 16 3 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+3) = 3+4*j.val
    omega
  rw [hl3]
  rw [SecondEncoder09N1_3]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 838570854 0 0 0 0 0 0 0)*b) SecondEncoder09N0_0Even SecondEncoder09N0_0Odd) SecondEncoder09N0_0Join
theorem SecondEncoder09Actual : ConcreteProjection.secondEncoder FinalMessageValues
    (parentIndex (pinnedQueries ⟨9,by omega⟩)) = Second09Value := by
  unfold ConcreteProjection.secondEncoder
  change naturalEval FinalMessageValues (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine16X ⟨63160,by omega⟩)) = _
  rw [SecondEncoder09X]
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1248188164:ZMod AspisCircleGroupOrder.P) = (word 1248188164 0 0 0 0 0 0 0) from embedded_scalar_word 1248188164,Second09Value]
  simpa only [Nat.one_mul,Nat.zero_add] using SecondEncoder09N0_0
#print axioms SecondEncoder09X
#print axioms SecondEncoder09Actual
end AspisRefine.PinnedArithmetic
