import AspisPinnedSecondEncoder02
import AspisPinnedNaturalEvalCells
import AspisPinnedScalarHornerCells
import R1NaturalEmbedding
import AspisPinnedFinalCoordinates
import AspisPinnedSecondValue03
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 AspisCircleTensorBinding AspisCircleGroupOrder
open AspisRefine.Pinned
attribute [local irreducible] naturalEval FinalMessageValues word
theorem CirclePower313663488 : (g^(313663488:Nat)).val = (972472573,1382604291) := by
  exact circle_power_even 156831744 922062500 278760289 972472573 1382604291 CirclePower156831744 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (772491955182886479) 972472573 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (514068817952125000) 1382604291 2147483647).mpr (by norm_num))
theorem SecondEncoder03X : AspisV5FriReleasedLineGeometry.storedLine16X ⟨9892,by omega⟩ = (972472573:ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine16X AspisV5FriReleasedLineGeometry.storedLine16Point AspisV5FriReleasedLineGeometry.line16Point
  change AspisCircleGroupOrder.X (g^(313663488:Int)) = _
  exact circle_nat_coordinate 313663488 972472573 1382604291 CirclePower313663488
theorem SecondEncoder03Double0 : doubledFactor ((word 972472573 0 0 0 0 0 0 0)) 1 = (word 2012230449 0 0 0 0 0 0 0) := by
  have h : doubledFactor (972472573 : ZMod AspisCircleGroupOrder.P) 1 = 2012230449 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1891405810474480657) 2012230449 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (972472573:ZMod AspisCircleGroupOrder.P) = (word 972472573 0 0 0 0 0 0 0) from embedded_scalar_word 972472573,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (2012230449:ZMod AspisCircleGroupOrder.P) = (word 2012230449 0 0 0 0 0 0 0) from embedded_scalar_word 2012230449] at hm
  exact hm
theorem SecondEncoder03Double1 : doubledFactor ((word 2012230449 0 0 0 0 0 0 0)) 1 = (word 150856353 0 0 0 0 0 0 0) := by
  have h : doubledFactor (2012230449 : ZMod AspisCircleGroupOrder.P) 1 = 150856353 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (8098142759765483201) 150856353 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (2012230449:ZMod AspisCircleGroupOrder.P) = (word 2012230449 0 0 0 0 0 0 0) from embedded_scalar_word 2012230449,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (150856353:ZMod AspisCircleGroupOrder.P) = (word 150856353 0 0 0 0 0 0 0) from embedded_scalar_word 150856353] at hm
  exact hm
theorem SecondEncoder03Double2 : doubledFactor ((word 150856353 0 0 0 0 0 0 0)) 1 = (word 385399376 0 0 0 0 0 0 0) := by
  have h : doubledFactor (150856353 : ZMod AspisCircleGroupOrder.P) 1 = 385399376 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (45515278480921217) 385399376 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (150856353:ZMod AspisCircleGroupOrder.P) = (word 150856353 0 0 0 0 0 0 0) from embedded_scalar_word 150856353,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (385399376:ZMod AspisCircleGroupOrder.P) = (word 385399376 0 0 0 0 0 0 0) from embedded_scalar_word 385399376] at hm
  exact hm
theorem SecondEncoder03Double3 : doubledFactor ((word 385399376 0 0 0 0 0 0 0)) 1 = (word 225409212 0 0 0 0 0 0 0) := by
  have h : doubledFactor (385399376 : ZMod AspisCircleGroupOrder.P) 1 = 225409212 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (297065358042378751) 225409212 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (385399376:ZMod AspisCircleGroupOrder.P) = (word 385399376 0 0 0 0 0 0 0) from embedded_scalar_word 385399376,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (225409212:ZMod AspisCircleGroupOrder.P) = (word 225409212 0 0 0 0 0 0 0) from embedded_scalar_word 225409212] at hm
  exact hm
theorem SecondEncoder03Double4 : doubledFactor ((word 225409212 0 0 0 0 0 0 0)) 1 = (word 180592467 0 0 0 0 0 0 0) := by
  have h : doubledFactor (225409212 : ZMod AspisCircleGroupOrder.P) 1 = 180592467 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (101618625708921887) 180592467 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (225409212:ZMod AspisCircleGroupOrder.P) = (word 225409212 0 0 0 0 0 0 0) from embedded_scalar_word 225409212,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (180592467:ZMod AspisCircleGroupOrder.P) = (word 180592467 0 0 0 0 0 0 0) from embedded_scalar_word 180592467] at hm
  exact hm
theorem SecondEncoder03Double5 : doubledFactor ((word 180592467 0 0 0 0 0 0 0)) 1 = (word 822337931 0 0 0 0 0 0 0) := by
  have h : doubledFactor (180592467 : ZMod AspisCircleGroupOrder.P) 1 = 822337931 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (65227278274292177) 822337931 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (180592467:ZMod AspisCircleGroupOrder.P) = (word 180592467 0 0 0 0 0 0 0) from embedded_scalar_word 180592467,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (822337931:ZMod AspisCircleGroupOrder.P) = (word 822337931 0 0 0 0 0 0 0) from embedded_scalar_word 822337931] at hm
  exact hm
theorem SecondEncoder03Twice0 : doubledFactor (word 972472573 0 0 0 0 0 0 0) 2 = (word 150856353 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder03Double0,SecondEncoder03Double1]
theorem SecondEncoder03Twice2 : doubledFactor (word 150856353 0 0 0 0 0 0 0) 2 = (word 225409212 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder03Double2,SecondEncoder03Double3]
theorem SecondEncoder03Twice4 : doubledFactor (word 225409212 0 0 0 0 0 0 0) 2 = (word 822337931 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder03Double4,SecondEncoder03Double5]
theorem SecondEncoder03N2_0Even : (word 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200) + (word 225409212 0 0 0 0 0 0 0) * (word 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909) = (word 2015375689 1215598617 780534565 1211742930 1384624706 322027279 2058232566 2124148580) := by
  exact scalar_horner_cells 225409212 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909 2015375689 1215598617 780534565 1211742930 1384624706 322027279 2058232566 2124148580
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (169416185223080715) 2015375689 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (182146592036771169) 1215598617 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (357243487531017479) 780534565 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (8072009988726764) 1211742930 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (306893603727414796) 1384624706 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (239637833634743393) 322027279 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (48685337531397338) 2058232566 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (414999979956317908) 2124148580 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_0Odd : (word 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927) + (word 225409212 0 0 0 0 0 0 0) * (word 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409) = (word 415019758 949656285 907984949 1214986211 1380065769 537828236 129609905 410184860) := by
  exact scalar_horner_cells 225409212 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409 415019758 949656285 907984949 1214986211 1380065769 537828236 129609905 410184860
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (293680146615237083) 415019758 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (210697369677824661) 949656285 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (157526213554828722) 907984949 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (258458050497528687) 1214986211 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (134640014796879143) 1380065769 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (401173982581889107) 537828236 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (388172031695491041) 129609905 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (248463482558446635) 410184860 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_0Join : (word 2015375689 1215598617 780534565 1211742930 1384624706 322027279 2058232566 2124148580) + (word 180592467 0 0 0 0 0 0 0) * (word 415019758 949656285 907984949 1214986211 1380065769 537828236 129609905 410184860) = (word 1238274737 1172152022 1389059214 1353901124 107891095 14697410 1377414056 565567992) := by
  exact scalar_horner_cells 180592467 2015375689 1215598617 780534565 1211742930 1384624706 322027279 2058232566 2124148580 415019758 949656285 907984949 1214986211 1380065769 537828236 129609905 410184860 1238274737 1172152022 1389059214 1353901124 107891095 14697410 1377414056 565567992
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (74949443966338675) 1238274737 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (171500772525803712) 1172152022 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (163975242719313748) 1389059214 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (219417358427215467) 1353901124 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (249229483230586829) 107891095 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (97127728283525491) 14697410 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (23406574549818201) 1377414056 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (74076297917598200) 565567992 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_0 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) (word 225409212 0 0 0 0 0 0 0) = (word 1238274737 1172152022 1389059214 1353901124 107891095 14697410 1377414056 565567992) := by
  rw [natural_eval_four (n := 1),SecondEncoder03Double4,SecondEncoder03Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 180592467 0 0 0 0 0 0 0)*b) SecondEncoder03N2_0Even SecondEncoder03N2_0Odd) SecondEncoder03N2_0Join
theorem SecondEncoder03N2_4Even : (word 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626) + (word 225409212 0 0 0 0 0 0 0) * (word 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860) = (word 520617432 1593377124 2100433244 1634592941 1720947686 765229835 695413479 1193858529) := by
  exact scalar_horner_cells 225409212 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860 520617432 1593377124 2100433244 1634592941 1720947686 765229835 695413479 1193858529
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (321710810530978122) 520617432 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (371637414099705056) 1593377124 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (551501670786608) 2100433244 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (341948390444120110) 1634592941 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (450942286651420841) 1720947686 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (141653575514060977) 765229835 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (210087816927799140) 695413479 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (46905147885587946) 1193858529 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_4Odd : (word 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811) + (word 225409212 0 0 0 0 0 0 0) * (word 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635) = (word 900120220 451344404 709363627 1773785086 1441560064 1000076626 29164228 529640137) := by
  exact scalar_horner_cells 225409212 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635 900120220 451344404 709363627 1773785086 1441560064 1000076626 29164228 529640137
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (283751481944215980) 900120220 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (437284682376404960) 451344404 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (417087684833735063) 709363627 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (301148176975267495) 1773785086 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (16527351268968173) 1441560064 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (404320184025945905) 1000076626 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (180154597904281462) 29164228 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (112843828023516431) 529640137 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_4Join : (word 520617432 1593377124 2100433244 1634592941 1720947686 765229835 695413479 1193858529) + (word 180592467 0 0 0 0 0 0 0) * (word 900120220 451344404 709363627 1773785086 1441560064 1000076626 29164228 529640137) = (word 1641133086 1299121308 2015297987 1949905651 146907214 1963211669 1642346694 1882762393) := by
  exact scalar_horner_cells 180592467 520617432 1593377124 2100433244 1634592941 1720947686 765229835 695413479 1193858529 900120220 451344404 709363627 1773785086 1441560064 1000076626 29164228 529640137 1641133086 1299121308 2015297987 1949905651 146907214 1963211669 1642346694 1882762393
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (162554931647000172) 1641133086 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (81509400978381792) 1299121308 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (128105729500431053) 2015297987 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (320332226243140103) 1949905651 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (260334890007385574) 146907214 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (180606305843606177) 1963211669 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5266840578083955) 1642346694 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (95649020156906508) 1882762393 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_4 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) (word 225409212 0 0 0 0 0 0 0) = (word 1641133086 1299121308 2015297987 1949905651 146907214 1963211669 1642346694 1882762393) := by
  rw [natural_eval_four (n := 1),SecondEncoder03Double4,SecondEncoder03Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 180592467 0 0 0 0 0 0 0)*b) SecondEncoder03N2_4Even SecondEncoder03N2_4Odd) SecondEncoder03N2_4Join
theorem SecondEncoder03N2_8Even : (word 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522) + (word 225409212 0 0 0 0 0 0 0) * (word 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864) = (word 761655731 102809653 1057291985 1244123296 2065509755 1364329876 345982457 52680974) := by
  exact scalar_horner_cells 225409212 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864 761655731 102809653 1057291985 1244123296 2065509755 1364329876 345982457 52680974
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (458036248811890334) 761655731 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (267449093116422436) 102809653 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (83117232480479604) 1057291985 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (78439053358954706) 1244123296 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (283643930686112814) 2065509755 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (254511671488387980) 1364329876 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (26929335757696460) 345982457 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (240438342254554690) 52680974 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_8Odd : (word 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772) + (word 225409212 0 0 0 0 0 0 0) * (word 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549) = (word 1135933097 1194735061 244976554 1149977670 253149006 619272803 1797673389 1689605753) := by
  exact scalar_horner_cells 225409212 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549 1135933097 1194735061 244976554 1149977670 253149006 619272803 1797673389 1689605753
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (169257642068431054) 1135933097 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (463624360324232713) 1194735061 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (264324762250241977) 244976554 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (57755613910852461) 1149977670 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (335078668332818114) 253149006 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (253547549370075669) 619272803 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (24813301312914060) 1797673389 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (66484121863254160) 1689605753 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_8Join : (word 761655731 102809653 1057291985 1244123296 2065509755 1364329876 345982457 52680974) + (word 180592467 0 0 0 0 0 0 0) * (word 1135933097 1194735061 244976554 1149977670 253149006 619272803 1797673389 1689605753) = (word 145850042 559911090 804107955 1171001379 1174240295 1923183918 546305073 1799822758) := by
  exact scalar_horner_cells 180592467 761655731 102809653 1057291985 1244123296 2065509755 1364329876 345982457 52680974 1135933097 1194735061 244976554 1149977670 253149006 619272803 1797673389 1689605753 145850042 559911090 804107955 1171001379 1174240295 1923183918 546305073 1799822758
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (205140961095836030) 145850042 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (215760152180195140) 559911090 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (44240921301310703) 804107955 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (207677305664335186) 1171001379 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (45716805577647557) 1174240295 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (111836004604104877) 1923183918 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (324646272525743120) 546305073 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (305130071244343625) 1799822758 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_8 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) (word 225409212 0 0 0 0 0 0 0) = (word 145850042 559911090 804107955 1171001379 1174240295 1923183918 546305073 1799822758) := by
  rw [natural_eval_four (n := 1),SecondEncoder03Double4,SecondEncoder03Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 180592467 0 0 0 0 0 0 0)*b) SecondEncoder03N2_8Even SecondEncoder03N2_8Odd) SecondEncoder03N2_8Join
theorem SecondEncoder03N2_12Even : (word 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325) + (word 225409212 0 0 0 0 0 0 0) * (word 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738) = (word 1099197420 1200669698 729612667 1043297989 1156725256 1997956240 244383259 1843692289) := by
  exact scalar_horner_cells 225409212 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738 1099197420 1200669698 729612667 1043297989 1156725256 1997956240 244383259 1843692289
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (173765362678087314) 1099197420 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (177870904836025016) 1200669698 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (269214887941774964) 729612667 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (29982109013274018) 1043297989 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (369518031987057830) 1156725256 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (40466649118596137) 1997956240 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (425858941738489140) 244383259 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (401406863456884781) 1843692289 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_12Odd : (word 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223) + (word 225409212 0 0 0 0 0 0 0) * (word 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288) = (word 1024850055 1093080393 1315686989 751336148 100577354 737571777 165296490 1924816402) := by
  exact scalar_horner_cells 225409212 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288 1024850055 1093080393 1315686989 751336148 100577354 737571777 165296490 1924816402
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (236279635917609568) 1024850055 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (127787336210258298) 1093080393 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (95124228273595479) 1315686989 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (193321538125748480) 751336148 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (91185417779857147) 100577354 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (366442688956512355) 737571777 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (311225553765455214) 165296490 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (436005949679885279) 1924816402 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_12Join : (word 1099197420 1200669698 729612667 1043297989 1156725256 1997956240 244383259 1843692289) + (word 180592467 0 0 0 0 0 0 0) * (word 1024850055 1093080393 1315686989 751336148 100577354 737571777 165296490 1924816402) = (word 1324870557 1133158906 743747859 582553667 316827459 60308572 713854124 1176114922) := by
  exact scalar_horner_cells 180592467 1099197420 1200669698 729612667 1043297989 1156725256 1997956240 244383259 1843692289 1024850055 1093080393 1315686989 751336148 100577354 737571777 165296490 1924816402 1324870557 1133158906 743747859 582553667 316827459 60308572 713854124 1176114922
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (185080200836733105) 1324870557 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (197402086001869229) 1133158906 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (237603159872924530) 743747859 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (135685649556895105) 582553667 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (18163513639917574) 316827459 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (133199908795960099) 60308572 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (29851301159924089) 713854124 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (347607344402936023) 1176114922 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_12 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) (word 225409212 0 0 0 0 0 0 0) = (word 1324870557 1133158906 743747859 582553667 316827459 60308572 713854124 1176114922) := by
  rw [natural_eval_four (n := 1),SecondEncoder03Double4,SecondEncoder03Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 180592467 0 0 0 0 0 0 0)*b) SecondEncoder03N2_12Even SecondEncoder03N2_12Odd) SecondEncoder03N2_12Join
theorem SecondEncoder03N1_0Even : (word 1238274737 1172152022 1389059214 1353901124 107891095 14697410 1377414056 565567992) + (word 150856353 0 0 0 0 0 0 0) * (word 1641133086 1299121308 2015297987 1949905651 146907214 1963211669 1642346694 1882762393) = (word 1748530816 1851638724 469815365 1643613980 1433169633 1738318780 793680421 550543793) := by
  exact scalar_horner_cells 150856353 1238274737 1172152022 1389059214 1353901124 107891095 14697410 1377414056 565567992 1641133086 1299121308 2015297987 1949905651 146907214 1963211669 1642346694 1882762393 1748530816 1851638724 469815365 1643613980 1433169633 1738318780 793680421 550543793
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (247575353379870095) 1748530816 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (195980703801621746) 1851638724 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (304020505916120625) 469815365 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (294155656557851927) 1643613980 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (22161886641321637) 1433169633 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (296162952567080567) 1738318780 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (247758433995861038) 793680421 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (284026668739100721) 550543793 2147483647).mpr (by norm_num))
theorem SecondEncoder03N1_0Odd : (word 145850042 559911090 804107955 1171001379 1174240295 1923183918 546305073 1799822758) + (word 150856353 0 0 0 0 0 0 0) * (word 1324870557 1133158906 743747859 582553667 316827459 60308572 713854124 1176114922) = (word 1481795337 1734263973 1885868698 691134607 739520174 567625749 1612542539 68732911) := by
  exact scalar_horner_cells 150856353 145850042 559911090 804107955 1171001379 1174240295 1923183918 546305073 1799822758 1324870557 1133158906 743747859 582553667 316827459 60308572 713854124 1176114922 1481795337 1734263973 1885868698 691134607 739520174 567625749 1612542539 68732911
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (199865140571948663) 1481795337 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (170944220488540908) 1734263973 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (112199090364406182) 1885868698 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (87881922801397830) 691134607 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (47795436169237322) 739520174 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (9097933149741834) 567625749 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (107689430266954845) 1612542539 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (177424409641622224) 68732911 2147483647).mpr (by norm_num))
theorem SecondEncoder03N1_0Join : (word 1748530816 1851638724 469815365 1643613980 1433169633 1738318780 793680421 550543793) + (word 385399376 0 0 0 0 0 0 0) * (word 1481795337 1734263973 1885868698 691134607 739520174 567625749 1612542539 68732911) = (word 124190013 1463828788 795268313 1520582910 2048823434 420270891 1500816430 605485752) := by
  exact scalar_horner_cells 385399376 1748530816 1851638724 469815365 1643613980 1433169633 1738318780 793680421 550543793 1481795337 1734263973 1885868698 691134607 739520174 567625749 1612542539 68732911 124190013 1463828788 795268313 1520582910 2048823434 420270891 1500816430 605485752
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (571082999988040528) 124190013 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (668384254865119572) 1463828788 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (726812619896947813) 795268313 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (266362847913419212) 1520582910 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (285010615032181057) 2048823434 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (218762611204451404) 420270891 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (621472889097736085) 1500816430 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (26489621560607329) 605485752 2147483647).mpr (by norm_num))
theorem SecondEncoder03N1_0 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) (word 150856353 0 0 0 0 0 0 0) = (word 124190013 1463828788 795268313 1520582910 2048823434 420270891 1500816430 605485752) := by
  rw [natural_eval_four (n := 4),SecondEncoder03Double2,SecondEncoder03Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+0) = 0+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder03N2_0]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+1) = 4+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder03N2_4]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+2) = 8+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder03N2_8]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+3) = 12+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder03N2_12]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 385399376 0 0 0 0 0 0 0)*b) SecondEncoder03N1_0Even SecondEncoder03N1_0Odd) SecondEncoder03N1_0Join
theorem SecondEncoder03N2_1Even : (word 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410) + (word 225409212 0 0 0 0 0 0 0) * (word 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958) = (word 1221114594 1763164934 1227332606 883756768 2110736125 1378181754 1320601913 135411234) := by
  exact scalar_horner_cells 225409212 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958 1221114594 1763164934 1227332606 883756768 2110736125 1378181754 1320601913 135411234
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (279571970134524015) 1221114594 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (151708898106134054) 1763164934 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (258285794404098271) 1227332606 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (234765926093353509) 883756768 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (168732119435074830) 2110736125 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (287862008788287625) 1378181754 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (184380411073834806) 1320601913 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (77411150612671506) 135411234 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_1Odd : (word 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642) + (word 225409212 0 0 0 0 0 0 0) * (word 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752) = (word 481682062 1249717874 1647729027 1983457381 574370478 624240251 346001986 832907724) := by
  exact scalar_horner_cells 225409212 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752 481682062 1249717874 1647729027 1983457381 574370478 624240251 346001986 832907724
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (132298258143369581) 481682062 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (310545352289591230) 1249717874 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (73289918405515246) 1647729027 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (442844108901224360) 1983457381 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (338408163807570385) 574370478 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (306582303737561221) 624240251 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (211588441643689248) 346001986 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (389122289617619066) 832907724 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_1Join : (word 1221114594 1763164934 1227332606 883756768 2110736125 1378181754 1320601913 135411234) + (word 180592467 0 0 0 0 0 0 0) * (word 481682062 1249717874 1647729027 1983457381 574370478 624240251 346001986 832907724) = (word 806057843 715144970 929715841 1244399618 1681444271 102319526 407645905 136658419) := by
  exact scalar_horner_cells 180592467 1221114594 1763164934 1227332606 883756768 2110736125 1378181754 1320601913 135411234 481682062 1249717874 1647729027 1983457381 574370478 624240251 346001986 832907724 806057843 715144970 929715841 1244399618 1681444271 102319526 407645905 136658419
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (86988153107341548) 806057843 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (225689635682820092) 715144970 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (297567451160772215) 929715841 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (358197462507905695) 1244399618 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (103726983704725351) 1681444271 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (112733088306970971) 102319526 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (62485353559241375) 407645905 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (150416860795926342) 136658419 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_1 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) (word 225409212 0 0 0 0 0 0 0) = (word 806057843 715144970 929715841 1244399618 1681444271 102319526 407645905 136658419) := by
  rw [natural_eval_four (n := 1),SecondEncoder03Double4,SecondEncoder03Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 180592467 0 0 0 0 0 0 0)*b) SecondEncoder03N2_1Even SecondEncoder03N2_1Odd) SecondEncoder03N2_1Join
theorem SecondEncoder03N2_5Even : (word 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055) + (word 225409212 0 0 0 0 0 0 0) * (word 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331) = (word 1522339950 1740606201 921557725 1683387667 1605949439 1211016037 1509041818 860907953) := by
  exact scalar_horner_cells 225409212 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331 1522339950 1740606201 921557725 1683387667 1605949439 1211016037 1509041818 860907953
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (307865065337490724) 1522339950 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (114328169931288895) 1740606201 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (165570137554249866) 921557725 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (284657714384066486) 1683387667 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (255060312999626750) 1605949439 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (15175052668620835) 1211016037 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (349997747438044265) 1509041818 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (391869256237581227) 860907953 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_5Odd : (word 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285) + (word 225409212 0 0 0 0 0 0 0) * (word 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097) = (word 481007480 480453376 660993550 1821900543 324713747 540251968 1056551845 1291480971) := by
  exact scalar_horner_cells 225409212 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097 481007480 480453376 660993550 1821900543 324713747 540251968 1056551845 1291480971
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (356359205005263322) 481007480 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (190955549894267105) 480453376 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (210417934522046992) 660993550 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (375513974498381583) 1821900543 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (43318866505822340) 324713747 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (111562948527973230) 540251968 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (239761325416388694) 1056551845 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (481502501084669849) 1291480971 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_5Join : (word 1522339950 1740606201 921557725 1683387667 1605949439 1211016037 1509041818 860907953) + (word 180592467 0 0 0 0 0 0 0) * (word 481007480 480453376 660993550 1821900543 324713747 540251968 1056551845 1291480971) = (word 1279520068 784951010 1288274175 1012750694 1185717569 2085530531 695574765 522460880) := by
  exact scalar_horner_cells 180592467 1522339950 1740606201 921557725 1683387667 1605949439 1211016037 1509041818 860907953 481007480 480453376 660993550 1821900543 324713747 540251968 1056551845 1291480971 1279520068 784951010 1288274175 1012750694 1185717569 2085530531 695574765 522460880
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (86866328980993110) 1279520068 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (86766262190924793) 784951010 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (119370456787145575) 1288274175 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (329021515372397248) 1012750694 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (58640858245493288) 1185717569 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (97565436913741093) 2085530531 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (190805305710993433) 695574765 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (233231735497353410) 522460880 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_5 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) (word 225409212 0 0 0 0 0 0 0) = (word 1279520068 784951010 1288274175 1012750694 1185717569 2085530531 695574765 522460880) := by
  rw [natural_eval_four (n := 1),SecondEncoder03Double4,SecondEncoder03Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 180592467 0 0 0 0 0 0 0)*b) SecondEncoder03N2_5Even SecondEncoder03N2_5Odd) SecondEncoder03N2_5Join
theorem SecondEncoder03N2_9Even : (word 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041) + (word 225409212 0 0 0 0 0 0 0) * (word 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747) = (word 1496824130 1830103139 1479986767 344169010 337743336 325309352 1247044803 1405901940) := by
  exact scalar_horner_cells 225409212 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747 1496824130 1830103139 1479986767 344169010 337743336 325309352 1247044803 1405901940
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (207228432515811056) 1496824130 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (112619082275419001) 1830103139 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (436482984809949283) 1479986767 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (152362101083013414) 344169010 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (243610635447736510) 337743336 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (129280931793812227) 325309352 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (293869495375385412) 1247044803 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (354292057498908405) 1405901940 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_9Odd : (word 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742) + (word 225409212 0 0 0 0 0 0 0) * (word 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285) = (word 967146967 1501887203 1134578853 1041106730 1202896524 1456539321 121492964 964298624) := by
  exact scalar_horner_cells 225409212 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285 967146967 1501887203 1134578853 1041106730 1202896524 1456539321 121492964 964298624
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (422086406398960420) 967146967 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (384488069968496426) 1501887203 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (74888253463605173) 1134578853 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (58765227468814807) 1041106730 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (446290271765768518) 1202896524 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (289926606087321933) 1456539321 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (459793471763041904) 121492964 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (402953518954766162) 964298624 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_9Join : (word 1496824130 1830103139 1479986767 344169010 337743336 325309352 1247044803 1405901940) + (word 180592467 0 0 0 0 0 0 0) * (word 967146967 1501887203 1134578853 1041106730 1202896524 1456539321 121492964 964298624) = (word 413537963 192262298 774439725 129561084 2048512955 1821240233 1619083164 2086316796) := by
  exact scalar_horner_cells 180592467 1496824130 1830103139 1479986767 344169010 337743336 325309352 1247044803 1405901940 967146967 1501887203 1134578853 1041106730 1202896524 1456539321 121492964 964298624 413537963 192262298 774439725 129561084 2048512955 1821240233 1619083164 2086316796
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (174659458218921719) 413537963 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (271229516975602940) 192262298 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (204896395549287118) 774439725 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (188016033125171920) 129561084 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (217234051152628044) 2048512955 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (263040029587204259) 1821240233 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (21940715338946991) 1619083164 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (174145068838767348) 2086316796 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_9 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) (word 225409212 0 0 0 0 0 0 0) = (word 413537963 192262298 774439725 129561084 2048512955 1821240233 1619083164 2086316796) := by
  rw [natural_eval_four (n := 1),SecondEncoder03Double4,SecondEncoder03Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 180592467 0 0 0 0 0 0 0)*b) SecondEncoder03N2_9Even SecondEncoder03N2_9Odd) SecondEncoder03N2_9Join
theorem SecondEncoder03N2_13Even : (word 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509) + (word 225409212 0 0 0 0 0 0 0) * (word 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963) = (word 1504498349 1320778010 985802742 210073719 856659144 492008372 441054830 106937644) := by
  exact scalar_horner_cells 225409212 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963 1504498349 1320778010 985802742 210073719 856659144 492008372 441054830 106937644
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (441392718714538496) 1504498349 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (413502113604132132) 1320778010 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (375435927664100861) 985802742 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (427081390327783409) 210073719 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (427445999337891082) 856659144 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (149340540199916248) 492008372 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (73126783603596694) 441054830 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (366243979516537665) 106937644 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_13Odd : (word 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964) + (word 225409212 0 0 0 0 0 0 0) * (word 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140) = (word 715704411 1238517413 833666585 337905808 849475222 1906779371 1827790216 174098008) := by
  exact scalar_horner_cells 225409212 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140 715704411 1238517413 833666585 337905808 849475222 1906779371 1827790216 174098008
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (85643205483708486) 715704411 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (127461161507003429) 1238517413 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (267443491062444345) 833666585 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (251077650836882682) 337905808 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (461518741525671139) 849475222 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (267221476686195683) 1906779371 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (53835810540312260) 1827790216 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (254402054142878644) 174098008 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_13Join : (word 1504498349 1320778010 985802742 210073719 856659144 492008372 441054830 106937644) + (word 180592467 0 0 0 0 0 0 0) * (word 715704411 1238517413 833666585 337905808 849475222 1906779371 1827790216 174098008) = (word 834514704 531307353 1750733062 484919241 1782430321 486679009 1024304871 486758954) := by
  exact scalar_horner_cells 180592467 1504498349 1320778010 985802742 210073719 856659144 492008372 441054830 106937644 715704411 1238517413 833666585 337905808 849475222 1906779371 1827790216 174098008 834514704 531307353 1750733062 484919241 1782430321 486679009 1024304871 486758954
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (129250826729770286) 834514704 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (223666916356905881) 531307353 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (150553906226417937) 1750733062 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (61023243690422055) 484919241 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (153408826853011818) 1782430321 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (344349991125606629) 486679009 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (330085144706957702) 1024304871 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (31440788871443380) 486758954 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_13 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) (word 225409212 0 0 0 0 0 0 0) = (word 834514704 531307353 1750733062 484919241 1782430321 486679009 1024304871 486758954) := by
  rw [natural_eval_four (n := 1),SecondEncoder03Double4,SecondEncoder03Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 180592467 0 0 0 0 0 0 0)*b) SecondEncoder03N2_13Even SecondEncoder03N2_13Odd) SecondEncoder03N2_13Join
theorem SecondEncoder03N1_1Even : (word 806057843 715144970 929715841 1244399618 1681444271 102319526 407645905 136658419) + (word 150856353 0 0 0 0 0 0 0) * (word 1279520068 784951010 1288274175 1012750694 1185717569 2085530531 695574765 522460880) = (word 1070152534 616618630 1601010477 936959522 802098613 1743492985 2021274580 1993360695) := by
  exact scalar_horner_cells 150856353 806057843 715144970 929715841 1244399618 1681444271 102319526 407645905 136658419 1279520068 784951010 1288274175 1012750694 1185717569 2085530531 695574765 522460880 1070152534 616618630 1601010477 936959522 802098613 1743492985 2021274580 1993360695
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (193023731854849847) 1070152534 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (118414847367411500) 616618630 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (194344344634299616) 1601010477 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (152779877439458600) 936959522 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (178873029828810128) 802098613 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (314615530079132969) 1743492985 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (104931872694377950) 2021274580 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (78816543078629059) 1993360695 2147483647).mpr (by norm_num))
theorem SecondEncoder03N1_1Odd : (word 413537963 192262298 774439725 129561084 2048512955 1821240233 1619083164 2086316796) + (word 150856353 0 0 0 0 0 0 0) * (word 834514704 531307353 1750733062 484919241 1782430321 486679009 1024304871 486758954) = (word 1540084649 1432680334 1545052107 507073074 447179921 305432540 33822823 513488136) := by
  exact scalar_horner_cells 150856353 413537963 192262298 774439725 129561084 2048512955 1821240233 1619083164 2086316796 834514704 531307353 1750733062 484919241 1782430321 486679009 1024304871 486758954 1540084649 1432680334 1545052107 507073074 447179921 305432540 33822823 513488136
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (125891845183852475) 1540084649 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (80151089787925907) 1432680334 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (264109205584282611) 1545052107 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (73153148326349157) 507073074 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (268890939751192268) 447179921 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (73418622200634410) 305432540 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (154522898818278627) 33822823 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (73430682676851558) 513488136 2147483647).mpr (by norm_num))
theorem SecondEncoder03N1_1Join : (word 1070152534 616618630 1601010477 936959522 802098613 1743492985 2021274580 1993360695) + (word 385399376 0 0 0 0 0 0 0) * (word 1540084649 1432680334 1545052107 507073074 447179921 305432540 33822823 513488136) = (word 695571215 1158589790 538438630 1096251120 1346561756 1265650650 295782677 1628884504) := by
  exact scalar_horner_cells 385399376 1070152534 616618630 1601010477 936959522 802098613 1743492985 2021274580 1993360695 1540084649 1432680334 1545052107 507073074 447179921 305432540 33822823 513488136 695571215 1158589790 538438630 1096251120 1346561756 1265650650 295782677 1628884504
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (593547663781931558) 695571215 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (552154107347690214) 1158589790 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (595462119526295709) 538438630 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (195425647242961346) 1096251120 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (172342863315227909) 1346561756 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (117713512069588025) 1265650650 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (13035296900033028) 295782677 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (197898009191163831) 1628884504 2147483647).mpr (by norm_num))
theorem SecondEncoder03N1_1 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) (word 150856353 0 0 0 0 0 0 0) = (word 695571215 1158589790 538438630 1096251120 1346561756 1265650650 295782677 1628884504) := by
  rw [natural_eval_four (n := 4),SecondEncoder03Double2,SecondEncoder03Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+0) = 1+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder03N2_1]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+1) = 5+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder03N2_5]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+2) = 9+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder03N2_9]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+3) = 13+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder03N2_13]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 385399376 0 0 0 0 0 0 0)*b) SecondEncoder03N1_1Even SecondEncoder03N1_1Odd) SecondEncoder03N1_1Join
theorem SecondEncoder03N2_2Even : (word 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473) + (word 225409212 0 0 0 0 0 0 0) * (word 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432) = (word 572954800 154883745 962066661 2014879869 895800860 928164544 47036815 116863457) := by
  exact scalar_horner_cells 225409212 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432 572954800 154883745 962066661 2014879869 895800860 928164544 47036815 116863457
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (273122137644069482) 572954800 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (452418428837082701) 154883745 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (448737994860625725) 962066661 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (399914081173049604) 2014879869 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (39656346601852835) 895800860 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (290205578717077985) 928164544 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (144629540454011381) 47036815 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (239313000758167057) 116863457 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_2Odd : (word 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874) + (word 225409212 0 0 0 0 0 0 0) * (word 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147) = (word 892409871 1517821089 1278389643 608589139 1492676184 1296309141 1114559537 842919662) := by
  exact scalar_horner_cells 225409212 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147 892409871 1517821089 1278389643 608589139 1492676184 1296309141 1114559537 842919662
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (389874903238499774) 892409871 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (445405154483327328) 1517821089 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (105278415682576697) 1278389643 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (419369983108351941) 608589139 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (160650858680479779) 1492676184 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (204564328527337277) 1296309141 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (144717858934000625) 1114559537 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (290532221631960038) 842919662 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_2Join : (word 572954800 154883745 962066661 2014879869 895800860 928164544 47036815 116863457) + (word 180592467 0 0 0 0 0 0 0) * (word 892409871 1517821089 1278389643 608589139 1492676184 1296309141 1114559537 842919662) = (word 1290327918 406012840 215546770 690669150 1593615993 1820823333 1936729229 401939097) := by
  exact scalar_horner_cells 180592467 572954800 154883745 962066661 2014879869 895800860 928164544 47036815 116863457 892409871 1517821089 1278389643 608589139 1492676184 1296309141 1114559537 842919662 1290327918 406012840 215546770 690669150 1593615993 1820823333 1936729229 401939097
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (161162500751996557) 1290327918 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (274107055082020308) 406012840 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (230867540378685942) 215546770 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (109906616016295782) 690669150 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (269566075396506788) 1593615993 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (234103666696005391) 1820823333 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (201281056452244594) 1936729229 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (152224941360249611) 401939097 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_2 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) (word 225409212 0 0 0 0 0 0 0) = (word 1290327918 406012840 215546770 690669150 1593615993 1820823333 1936729229 401939097) := by
  rw [natural_eval_four (n := 1),SecondEncoder03Double4,SecondEncoder03Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 180592467 0 0 0 0 0 0 0)*b) SecondEncoder03N2_2Even SecondEncoder03N2_2Odd) SecondEncoder03N2_2Join
theorem SecondEncoder03N2_6Even : (word 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071) + (word 225409212 0 0 0 0 0 0 0) * (word 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243) = (word 172177586 1026003760 1327851934 200761759 46584982 1271142145 576199462 1004780978) := by
  exact scalar_horner_cells 225409212 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243 172177586 1026003760 1327851934 200761759 46584982 1271142145 576199462 1004780978
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (315661872734949144) 172177586 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (95277090164873004) 1026003760 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (394055113736813451) 1327851934 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (23274610503057754) 200761759 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (24132944530201348) 46584982 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (265895415635954192) 1271142145 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (248685289867908926) 576199462 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (181328467128439587) 1004780978 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_6Odd : (word 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363) + (word 225409212 0 0 0 0 0 0 0) * (word 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641) = (word 338155936 644381533 1787188767 1425699311 1307965480 1840055965 1944585092 498852001) := by
  exact scalar_horner_cells 225409212 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641 338155936 644381533 1787188767 1425699311 1307965480 1840055965 1944585092 498852001
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (456817748987213563) 338155936 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (304240436333427004) 644381533 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (145688144257951983) 1787188767 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (43162483552666070) 1425699311 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (303697922498236635) 1307965480 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (450337420084064159) 1840055965 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (479001069836075430) 1944585092 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (347290372991892255) 498852001 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_6Join : (word 172177586 1026003760 1327851934 200761759 46584982 1271142145 576199462 1004780978) + (word 180592467 0 0 0 0 0 0 0) * (word 338155936 644381533 1787188767 1425699311 1307965480 1840055965 1944585092 498852001) = (word 1508577886 850932213 549642917 1277178706 732790451 113828233 806059763 2004135852) := by
  exact scalar_horner_cells 180592467 172177586 1026003760 1327851934 200761759 46584982 1271142145 576199462 1004780978 338155936 644381533 1787188767 1425699311 1307965480 1840055965 1944585092 498852001 1508577886 850932213 549642917 1277178706 732790451 113828233 806059763 2004135852
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (61068414885111698) 1508577886 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (116370451759715671) 850932213 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (322752829755070123) 549642917 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (257470555974451996) 1277178706 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (236208712830624142) 732790451 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (332300247408557800) 113828233 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (351177419631901426) 806059763 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (90088914533257445) 2004135852 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_6 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) (word 225409212 0 0 0 0 0 0 0) = (word 1508577886 850932213 549642917 1277178706 732790451 113828233 806059763 2004135852) := by
  rw [natural_eval_four (n := 1),SecondEncoder03Double4,SecondEncoder03Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 180592467 0 0 0 0 0 0 0)*b) SecondEncoder03N2_6Even SecondEncoder03N2_6Odd) SecondEncoder03N2_6Join
theorem SecondEncoder03N2_10Even : (word 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547) + (word 225409212 0 0 0 0 0 0 0) * (word 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058) = (word 1141611989 1322876598 945214390 606178741 553734620 616125001 486136889 235992247) := by
  exact scalar_horner_cells 225409212 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058 1141611989 1322876598 945214390 606178741 553734620 616125001 486136889 235992247
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (242889848397875142) 1141611989 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (420486028926501653) 1322876598 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (364642432148038398) 945214390 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (42685887392399496) 606178741 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (310550091090016905) 553734620 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (301757285931758843) 616125001 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (51257789440173785) 486136889 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (325465895856529843) 235992247 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_10Odd : (word 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010) + (word 225409212 0 0 0 0 0 0 0) * (word 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762) = (word 1196445383 936348018 664397961 744079795 1884755041 455159658 1957238309 571419201) := by
  exact scalar_horner_cells 225409212 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762 1196445383 936348018 664397961 744079795 1884755041 455159658 1957238309 571419201
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (207890153531451595) 1196445383 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (298665360771867730) 936348018 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (281728788336220891) 664397961 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (203841573026357258) 744079795 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (476484770845258658) 1884755041 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (293045629662197893) 455159658 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (22544774909715825) 1957238309 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (457353885692819554) 571419201 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_10Join : (word 1141611989 1322876598 945214390 606178741 553734620 616125001 486136889 235992247) + (word 180592467 0 0 0 0 0 0 0) * (word 1196445383 936348018 664397961 744079795 1884755041 455159658 1957238309 571419201) = (word 295109790 2013814540 609868559 1369264849 2084219492 1358206382 1317766592 1083851670) := by
  exact scalar_horner_cells 180592467 1141611989 1322876598 945214390 606178741 553734620 616125001 486136889 235992247 1196445383 936348018 664397961 744079795 1884755041 455159658 1957238309 571419201 295109790 2013814540 609868559 1369264849 2084219492 1358206382 1317766592 1083851670
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (216069024488341850) 295109790 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (169097399864057004) 2013814540 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (119985267791974177) 609868559 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (134375206430083006) 1369264849 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (340372563098610767) 2084219492 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (82198406133221287) 1358206382 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (353462495215355192) 1317766592 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (103194003435751114) 1083851670 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_10 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) (word 225409212 0 0 0 0 0 0 0) = (word 295109790 2013814540 609868559 1369264849 2084219492 1358206382 1317766592 1083851670) := by
  rw [natural_eval_four (n := 1),SecondEncoder03Double4,SecondEncoder03Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 180592467 0 0 0 0 0 0 0)*b) SecondEncoder03N2_10Even SecondEncoder03N2_10Odd) SecondEncoder03N2_10Join
theorem SecondEncoder03N2_14Even : (word 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597) + (word 225409212 0 0 0 0 0 0 0) * (word 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208) = (word 218826675 1839301443 551772357 2122435598 250787379 1662245085 2068471670 323598965) := by
  exact scalar_horner_cells 225409212 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208 218826675 1839301443 551772357 2122435598 250787379 1662245085 2068471670 323598965
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (226424890637561657) 218826675 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (230502817674801429) 1839301443 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (352907722113929565) 551772357 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (322930108250406301) 2122435598 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (328467519664082755) 250787379 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (35733010709344998) 1662245085 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (363639764566576790) 2068471670 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (220172101262069693) 323598965 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_14Odd : (word 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824) + (word 225409212 0 0 0 0 0 0 0) * (word 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825) = (word 869210216 78948971 1694903953 1378258253 693231938 514838301 755928722 1448757251) := by
  exact scalar_horner_cells 225409212 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825 869210216 78948971 1694903953 1378258253 693231938 514838301 755928722 1448757251
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (192712638582868521) 869210216 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (212124721730383308) 78948971 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (230602909595706962) 1694903953 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (316111170469655151) 1378258253 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (238974456980036929) 693231938 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (216531693617365570) 514838301 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (347262191821069395) 755928722 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (417249543563086724) 1448757251 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_14Join : (word 218826675 1839301443 551772357 2122435598 250787379 1662245085 2068471670 323598965) + (word 180592467 0 0 0 0 0 0 0) * (word 869210216 78948971 1694903953 1378258253 693231938 514838301 755928722 1448757251) = (word 619439439 670271324 1673685397 1028914956 2082883677 1868735610 1921992242 617936660) := by
  exact scalar_horner_cells 180592467 218826675 1839301443 551772357 2122435598 250787379 1662245085 2068471670 323598965 869210216 78948971 1694903953 1378258253 693231938 514838301 755928722 1448757251 619439439 670271324 1673685397 1028914956 2082883677 1868735610 1921992242 617936660
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (156972817467869547) 619439439 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (14257591279302900) 670271324 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (306086886752094408) 1673685397 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (248903060194815749) 1028914956 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (125192466137398425) 2082883677 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (92975920545923652) 1868735610 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (136515034850608844) 1921992242 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (261634646365827182) 617936660 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_14 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) (word 225409212 0 0 0 0 0 0 0) = (word 619439439 670271324 1673685397 1028914956 2082883677 1868735610 1921992242 617936660) := by
  rw [natural_eval_four (n := 1),SecondEncoder03Double4,SecondEncoder03Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 180592467 0 0 0 0 0 0 0)*b) SecondEncoder03N2_14Even SecondEncoder03N2_14Odd) SecondEncoder03N2_14Join
theorem SecondEncoder03N1_2Even : (word 1290327918 406012840 215546770 690669150 1593615993 1820823333 1936729229 401939097) + (word 150856353 0 0 0 0 0 0 0) * (word 1508577886 850932213 549642917 1277178706 732790451 113828233 806059763 2004135852) = (word 2100128648 618010044 1524455606 1142715027 1391187257 886528888 1648657689 1087219939) := by
  exact scalar_horner_cells 150856353 1290327918 406012840 215546770 690669150 1593615993 1820823333 1936729229 401939097 1508577886 850932213 549642917 1277178706 732790451 113828233 806059763 2004135852 2100128648 618010044 1524455606 1142715027 1391187257 886528888 1648657689 1087219939
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (227578559388737676) 2100128648 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (128368530709412029) 618010044 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (82917126126448471) 1524455606 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (192670522407088368) 1142715027 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (110546096544701196) 1391187257 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (17171713919637582) 886528888 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (121599238082953568) 1648657689 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (302336625951206853) 1087219939 2147483647).mpr (by norm_num))
theorem SecondEncoder03N1_2Odd : (word 295109790 2013814540 609868559 1369264849 2084219492 1358206382 1317766592 1083851670) + (word 150856353 0 0 0 0 0 0 0) * (word 619439439 670271324 1673685397 1028914956 2082883677 1868735610 1921992242 617936660) = (word 604828484 1047146100 169267523 2110010857 1355934434 1469502175 1309998491 1040428226) := by
  exact scalar_horner_cells 150856353 295109790 2013814540 609868559 1369264849 2084219492 1358206382 1317766592 1083851670 619439439 670271324 1673685397 1028914956 2082883677 1868735610 1921992242 617936660 604828484 1047146100 169267523 2110010857 1355934434 1469502175 1309998491 1040428226
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (93446374967015757) 604828484 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (101114689472935912) 1047146100 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (252486075670645700) 169267523 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (155218359178580317) 2110010857 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (314216237319669473) 1355934434 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (281910640204036712) 1469502175 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (289944741440180018) 1309998491 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (93219671996452650) 1040428226 2147483647).mpr (by norm_num))
theorem SecondEncoder03N1_2Join : (word 2100128648 618010044 1524455606 1142715027 1391187257 886528888 1648657689 1087219939) + (word 385399376 0 0 0 0 0 0 0) * (word 604828484 1047146100 169267523 2110010857 1355934434 1469502175 1309998491 1040428226) = (word 844177449 1331194507 314634883 1994568159 513708179 720332573 390183283 1619639447) := by
  exact scalar_horner_cells 385399376 2100128648 618010044 1524455606 1142715027 1391187257 886528888 1648657689 1087219939 604828484 1047146100 169267523 2110010857 1355934434 1469502175 1309998491 1040428226 844177449 1331194507 314634883 1994568159 513708179 720332573 390183283 1619639447
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (233100522420754632) 844177449 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (403569454138843644) 1331194507 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (65235599265721254) 314634883 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (813196868783740259) 1994568159 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (522576286151700441) 513708179 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (566345222162171688) 720332573 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (504872602640999305) 390183283 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (400980390160406915) 1619639447 2147483647).mpr (by norm_num))
theorem SecondEncoder03N1_2 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) (word 150856353 0 0 0 0 0 0 0) = (word 844177449 1331194507 314634883 1994568159 513708179 720332573 390183283 1619639447) := by
  rw [natural_eval_four (n := 4),SecondEncoder03Double2,SecondEncoder03Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+0) = 2+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder03N2_2]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+1) = 6+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder03N2_6]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+2) = 10+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder03N2_10]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+3) = 14+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder03N2_14]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 385399376 0 0 0 0 0 0 0)*b) SecondEncoder03N1_2Even SecondEncoder03N1_2Odd) SecondEncoder03N1_2Join
theorem SecondEncoder03N2_3Even : (word 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197) + (word 225409212 0 0 0 0 0 0 0) * (word 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545) = (word 1329754903 1785717192 334798399 218318195 1108214004 1319676135 1385462731 148085510) := by
  exact scalar_horner_cells 225409212 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545 1329754903 1785717192 334798399 218318195 1108214004 1319676135 1385462731 148085510
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (170415709326119609) 1329754903 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (425755975733916717) 1785717192 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (444636646212454630) 334798399 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (466727101703059916) 218318195 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (150140087632605626) 1108214004 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (323133523541141619) 1319676135 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (241831931625220627) 1385462731 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (218141691805539737) 148085510 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_3Odd : (word 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592) + (word 225409212 0 0 0 0 0 0 0) * (word 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735) = (word 1660767605 107121470 1160678639 300836776 1396162187 1579779510 147129025 811380231) := by
  exact scalar_horner_cells 225409212 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735 1660767605 107121470 1160678639 300836776 1396162187 1579779510 147129025 811380231
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (278026759453396411) 1660767605 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (173637302941173460) 107121470 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (66807081399999376) 1160678639 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (29463630556499360) 300836776 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (366538527515301081) 1396162187 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (40420870791516308) 1579779510 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (226925471151463354) 147129025 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (409806287295796412) 811380231 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_3Join : (word 1329754903 1785717192 334798399 218318195 1108214004 1319676135 1385462731 148085510) + (word 180592467 0 0 0 0 0 0 0) * (word 1660767605 107121470 1160678639 300836776 1396162187 1579779510 147129025 811380231) = (word 1425034798 765590998 561192646 1982480519 1968809577 498611154 719981218 542934855) := by
  exact scalar_horner_cells 180592467 1329754903 1785717192 334798399 218318195 1108214004 1319676135 1385462731 148085510 1660767605 107121470 1160678639 300836776 1396162187 1579779510 147129025 811380231 1425034798 765590998 561192646 1982480519 1968809577 498611154 719981218 542934855
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (299922120230386438) 1425034798 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (19345332321683682) 765590998 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (209609819146010812) 561192646 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (54328855760484587) 1982480519 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (252136374790659333) 1968809577 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (285296280346627305) 498611154 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (26570394977517406) 719981218 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (146529157739405387) 542934855 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_3 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) (word 225409212 0 0 0 0 0 0 0) = (word 1425034798 765590998 561192646 1982480519 1968809577 498611154 719981218 542934855) := by
  rw [natural_eval_four (n := 1),SecondEncoder03Double4,SecondEncoder03Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 180592467 0 0 0 0 0 0 0)*b) SecondEncoder03N2_3Even SecondEncoder03N2_3Odd) SecondEncoder03N2_3Join
theorem SecondEncoder03N2_7Even : (word 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856) + (word 225409212 0 0 0 0 0 0 0) * (word 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086) = (word 2062531987 860424764 1522504614 1604984155 1869242667 836898551 1865602364 255439897) := by
  exact scalar_horner_cells 225409212 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086 2062531987 860424764 1522504614 1604984155 1869242667 836898551 1865602364 255439897
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (304999742872000071) 2062531987 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (164966539969487321) 860424764 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (15138650984809115) 1522504614 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (365131567305569000) 1604984155 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (53257259159910088) 1869242667 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (284813378184697459) 836898551 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (187744371737416759) 1865602364 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (173415216773170088) 255439897 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_7Odd : (word 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752) + (word 225409212 0 0 0 0 0 0 0) * (word 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067) = (word 187875216 1265500245 1330115416 2073274580 304334009 201125529 1584016810 158684546) := by
  exact scalar_horner_cells 225409212 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067 187875216 1265500245 1330115416 2073274580 304334009 201125529 1584016810 158684546
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (203563516287539119) 187875216 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (323277415628732964) 1265500245 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (454508090514635250) 1330115416 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (128602558490075684) 2073274580 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (211719564806023444) 304334009 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (166625945021381573) 201125529 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (208237651132845974) 1584016810 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (205443382640742956) 158684546 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_7Join : (word 2062531987 860424764 1522504614 1604984155 1869242667 836898551 1865602364 255439897) + (word 180592467 0 0 0 0 0 0 0) * (word 187875216 1265500245 1330115416 2073274580 304334009 201125529 1584016810 158684546) = (word 754933115 322883658 300542589 306572301 480482455 1721861749 1919602738 926009971) := by
  exact scalar_horner_cells 180592467 2062531987 860424764 1522504614 1604984155 1869242667 836898551 1865602364 255439897 187875216 1265500245 1330115416 2073274580 304334009 201125529 1584016810 158684546 754933115 322883658 300542589 306572301 480482455 1721861749 1919602738 926009971
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (33928850808129859) 754933115 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (228539812094079179) 322883658 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (240208825892675886) 300542589 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (374417772775573015) 306572301 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (54960431346552870) 480482455 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (36321756295688594) 1721861749 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (286061505352972634) 1919602738 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (28657233892354879) 926009971 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_7 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) (word 225409212 0 0 0 0 0 0 0) = (word 754933115 322883658 300542589 306572301 480482455 1721861749 1919602738 926009971) := by
  rw [natural_eval_four (n := 1),SecondEncoder03Double4,SecondEncoder03Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 180592467 0 0 0 0 0 0 0)*b) SecondEncoder03N2_7Even SecondEncoder03N2_7Odd) SecondEncoder03N2_7Join
theorem SecondEncoder03N2_11Even : (word 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563) + (word 225409212 0 0 0 0 0 0 0) * (word 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138) = (word 1494757916 764636134 1898604318 1473033127 179439104 573380129 249769854 1311527017) := by
  exact scalar_horner_cells 225409212 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138 1494757916 764636134 1898604318 1473033127 179439104 573380129 249769854 1311527017
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (302039891363369664) 1494757916 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (242052039488276942) 764636134 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (117394546956452783) 1898604318 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (430743615713056149) 1473033127 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (134986293186847581) 179439104 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (280431454719344713) 573380129 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (455335727484359841) 249769854 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (459171445724787819) 1311527017 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_11Odd : (word 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091) + (word 225409212 0 0 0 0 0 0 0) * (word 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183) = (word 1642637118 419273023 419460504 688102613 1113867544 21118036 131944434 417606569) := by
  exact scalar_horner_cells 225409212 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183 1642637118 419273023 419460504 688102613 1113867544 21118036 131944434 417606569
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (313896155168786807) 1642637118 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (104350427010049261) 419273023 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (81809648377342646) 419460504 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (380228303412653460) 688102613 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (17987891076822352) 1113867544 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (408487201117815408) 21118036 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (98699196804104999) 131944434 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (29621517965963887) 417606569 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_11Join : (word 1494757916 764636134 1898604318 1473033127 179439104 573380129 249769854 1311527017) + (word 180592467 0 0 0 0 0 0 0) * (word 1642637118 419273023 419460504 688102613 1113867544 21118036 131944434 417606569) = (word 1876671636 2098281918 1513893480 772984453 1861984658 1781918348 1783281700 1964461363) := by
  exact scalar_horner_cells 180592467 1494757916 764636134 1898604318 1473033127 179439104 573380129 249769854 1311527017 1642637118 419273023 419460504 688102613 1113867544 21118036 131944434 417606569 1876671636 2098281918 1513893480 772984453 1861984658 1781918348 1783281700 1964461363
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (296647891020148022) 1876671636 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (75717550334753875) 2098281918 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (75751409125027686) 1513893480 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (124266149903849398) 772984453 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (201156087861630152) 1861984658 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3813758792814941) 1781918348 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (23828171092748532) 1783281700 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (75416601842642740) 1964461363 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_11 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) (word 225409212 0 0 0 0 0 0 0) = (word 1876671636 2098281918 1513893480 772984453 1861984658 1781918348 1783281700 1964461363) := by
  rw [natural_eval_four (n := 1),SecondEncoder03Double4,SecondEncoder03Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 180592467 0 0 0 0 0 0 0)*b) SecondEncoder03N2_11Even SecondEncoder03N2_11Odd) SecondEncoder03N2_11Join
theorem SecondEncoder03N2_15Even : (word 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518) + (word 225409212 0 0 0 0 0 0 0) * (word 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376) = (word 1937244724 127862357 1412839294 1028310557 2003068068 1668668292 54153279 438559283) := by
  exact scalar_horner_cells 225409212 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376 1937244724 127862357 1412839294 1028310557 2003068068 1668668292 54153279 438559283
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (399761523857131579) 1937244724 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (417266986251856411) 127862357 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (366269733446334139) 1412839294 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (205049842099670688) 1028310557 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (469256882173648729) 2003068068 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (236650515577199293) 1668668292 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (330118232164839086) 54153279 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (21266318393919230) 438559283 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_15Odd : (word 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715) + (word 225409212 0 0 0 0 0 0 0) * (word 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641) = (word 417221207 2028089512 35510442 919924976 964891780 759748201 1696522434 99589487) := by
  exact scalar_horner_cells 225409212 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641 417221207 2028089512 35510442 919924976 964891780 759748201 1696522434 99589487
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7264546752998453) 417221207 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (462625774819281223) 2028089512 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (354599305203827785) 35510442 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (431773397993193908) 919924976 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (71660823743161917) 964891780 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (49448670032657358) 759748201 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (264916921580029872) 1696522434 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (258702974187039607) 99589487 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_15Join : (word 1937244724 127862357 1412839294 1028310557 2003068068 1668668292 54153279 438559283) + (word 180592467 0 0 0 0 0 0 0) * (word 417221207 2028089512 35510442 919924976 964891780 759748201 1696522434 99589487) = (word 470975698 1599049639 991993252 828793703 1409559122 1057520804 1243390364 464038122) := by
  exact scalar_horner_cells 180592467 1937244724 127862357 1412839294 1028310557 2003068068 1668668292 54153279 438559283 417221207 2028089512 35510442 919924976 964891780 759748201 1696522434 99589487 470975698 1599049639 991993252 828793703 1409559122 1057520804 1243390364 464038122
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (75347008994092393) 470975698 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (366257688396768461) 1599049639 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6412919737879708) 991993252 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (166131521899066349) 828793703 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (174252188941289328) 1409559122 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (137204803586070159) 1057520804 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (306379171731057957) 1243390364 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (17985111583153712) 464038122 2147483647).mpr (by norm_num))
theorem SecondEncoder03N2_15 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) (word 225409212 0 0 0 0 0 0 0) = (word 470975698 1599049639 991993252 828793703 1409559122 1057520804 1243390364 464038122) := by
  rw [natural_eval_four (n := 1),SecondEncoder03Double4,SecondEncoder03Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 180592467 0 0 0 0 0 0 0)*b) SecondEncoder03N2_15Even SecondEncoder03N2_15Odd) SecondEncoder03N2_15Join
theorem SecondEncoder03N1_3Even : (word 1425034798 765590998 561192646 1982480519 1968809577 498611154 719981218 542934855) + (word 150856353 0 0 0 0 0 0 0) * (word 754933115 322883658 300542589 306572301 480482455 1721861749 1919602738 926009971) = (word 1338565835 1719691679 224204828 1621675012 1956998834 1389868744 1163312331 2062415460) := by
  exact scalar_horner_cells 150856353 1425034798 765590998 561192646 1982480519 1968809577 498611154 719981218 542934855 754933115 322883658 300542589 306572301 480482455 1721861749 1919602738 926009971 1338565835 1719691679 224204828 1621675012 1956998834 1389868744 1163312331 2062415460
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (113886457912864393) 1338565835 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (48709051854770272) 1719691679 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (45338759458910563) 224204828 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (46248381242158772) 1621675012 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (72483832810596192) 1956998834 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (259753784322952551) 1389868744 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (289584268983475732) 1163312331 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (139694487609630618) 2062415460 2147483647).mpr (by norm_num))
theorem SecondEncoder03N1_3Odd : (word 1876671636 2098281918 1513893480 772984453 1861984658 1781918348 1783281700 1964461363) + (word 150856353 0 0 0 0 0 0 0) * (word 470975698 1599049639 991993252 828793703 1409559122 1057520804 1243390364 464038122) = (word 1178959682 1638467778 1143303054 461087322 1541900998 1595319259 1767431465 8094531) := by
  exact scalar_horner_cells 150856353 1876671636 2098281918 1513893480 772984453 1861984658 1781918348 1783281700 1964461363 470975698 1599049639 991993252 828793703 1409559122 1057520804 1243390364 464038122 1178959682 1638467778 1143303054 461087322 1541900998 1595319259 1767431465 8094531
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (71049678028581030) 1178959682 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (241226798903788485) 1638467778 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (149648485711223436) 1143303054 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (125028796196929612) 461087322 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (212640950344786724) 1541900998 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (159533733494986160) 1595319259 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (187573337451664192) 1767431465 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (70003100702350429) 8094531 2147483647).mpr (by norm_num))
theorem SecondEncoder03N1_3Join : (word 1338565835 1719691679 224204828 1621675012 1956998834 1389868744 1163312331 2062415460) + (word 385399376 0 0 0 0 0 0 0) * (word 1178959682 1638467778 1143303054 461087322 1541900998 1595319259 1767431465 8094531) = (word 1149443130 1965485416 2063514281 1398772631 1814235855 472953768 443260706 1239667686) := by
  exact scalar_horner_cells 385399376 1338565835 1719691679 224204828 1621675012 1956998834 1389868744 1163312331 2062415460 1178959682 1638467778 1143303054 461087322 1541900998 1595319259 1767431465 8094531 1149443130 1965485416 2063514281 1398772631 1814235855 472953768 443260706 1239667686
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (454370327110524267) 1149443130 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (631464460956998207) 1965485416 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (440628283814699132) 2063514281 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (177702767801986084) 1398772631 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (594247684439976082) 1814235855 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (614835048329251128) 472953768 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (681166984897078171) 443260706 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3119629258828116) 1239667686 2147483647).mpr (by norm_num))
theorem SecondEncoder03N1_3 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) (word 150856353 0 0 0 0 0 0 0) = (word 1149443130 1965485416 2063514281 1398772631 1814235855 472953768 443260706 1239667686) := by
  rw [natural_eval_four (n := 4),SecondEncoder03Double2,SecondEncoder03Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+0) = 3+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder03N2_3]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+1) = 7+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder03N2_7]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+2) = 11+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder03N2_11]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+3) = 15+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder03N2_15]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 385399376 0 0 0 0 0 0 0)*b) SecondEncoder03N1_3Even SecondEncoder03N1_3Odd) SecondEncoder03N1_3Join
theorem SecondEncoder03N0_0Even : (word 124190013 1463828788 795268313 1520582910 2048823434 420270891 1500816430 605485752) + (word 972472573 0 0 0 0 0 0 0) * (word 695571215 1158589790 538438630 1096251120 1346561756 1265650650 295782677 1628884504) = (word 1762974469 1046593698 1266941072 1602074050 1898069083 1871755507 735276296 1094318701) := by
  exact scalar_horner_cells 972472573 124190013 1463828788 795268313 1520582910 2048823434 420270891 1500816430 605485752 695571215 1158589790 538438630 1096251120 1346561756 1265650650 295782677 1628884504 1762974469 1046593698 1266941072 1602074050 1898069083 1871755507 735276296 1094318701
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (676423929279976208) 1762974469 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1126696795596658458) 1046593698 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (523616800713963303) 1266941072 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1066074148841114670) 1602074050 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1309494377609541622) 1898069083 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1230810544544893341) 1871755507 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (287640542451834351) 735276296 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1584045505330194544) 1094318701 2147483647).mpr (by norm_num))
theorem SecondEncoder03N0_0Odd : (word 844177449 1331194507 314634883 1994568159 513708179 720332573 390183283 1619639447) + (word 972472573 0 0 0 0 0 0 0) * (word 1149443130 1965485416 2063514281 1398772631 1814235855 472953768 443260706 1239667686) = (word 1708260179 1205614462 1670821287 585373496 1883082841 637729856 1939495317 1008241797) := by
  exact scalar_horner_cells 972472573 844177449 1331194507 314634883 1994568159 513708179 720332573 390183283 1619639447 1149443130 1965485416 2063514281 1398772631 1814235855 472953768 443260706 1239667686 1708260179 1205614462 1670821287 585373496 1883082841 637729856 1939495317 1008241797
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1117801918992450939) 1708260179 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1911380661022689875) 1205614462 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2006711042580949896) 1670821287 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1360268021505117722) 585373496 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1764294610454413094) 1883082841 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (459934568397337637) 637729856 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (431058879663799821) 1939495317 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1205542825889015525) 1008241797 2147483647).mpr (by norm_num))
theorem SecondEncoder03N0_0Join : (word 1762974469 1046593698 1266941072 1602074050 1898069083 1871755507 735276296 1094318701) + (word 2012230449 0 0 0 0 0 0 0) * (word 1708260179 1205614462 1670821287 585373496 1883082841 637729856 1939495317 1008241797) = (word 1301268736 973868797 745407954 1794627248 1279816938 771873924 926527610 1844115350) := by
  exact scalar_horner_cells 2012230449 1762974469 1046593698 1266941072 1602074050 1898069083 1871755507 735276296 1094318701 1708260179 1205614462 1670821287 585373496 1883082841 637729856 1939495317 1008241797 1301268736 973868797 745407954 1794627248 1279816938 771873924 926527610 1844115350
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3437413148760964840) 1301268736 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2425974131237747136) 973868797 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3362077469805708935) 745407954 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1177906374290853754) 1794627248 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3789196632547694692) 1279816938 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1283259436351340851) 771873924 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3902711533295583629) 926527610 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2028814844972195554) 1844115350 2147483647).mpr (by norm_num))
theorem SecondEncoder03N0_0 : naturalEval (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) (word 972472573 0 0 0 0 0 0 0) = (word 1301268736 973868797 745407954 1794627248 1279816938 771873924 926527610 1844115350) := by
  rw [natural_eval_four (n := 16),SecondEncoder03Double0,SecondEncoder03Twice0]
  have hl0 : laneCoefficients 16 0 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+0) = 0+4*j.val
    omega
  rw [hl0]
  rw [SecondEncoder03N1_0]
  have hl1 : laneCoefficients 16 1 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+1) = 1+4*j.val
    omega
  rw [hl1]
  rw [SecondEncoder03N1_1]
  have hl2 : laneCoefficients 16 2 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+2) = 2+4*j.val
    omega
  rw [hl2]
  rw [SecondEncoder03N1_2]
  have hl3 : laneCoefficients 16 3 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+3) = 3+4*j.val
    omega
  rw [hl3]
  rw [SecondEncoder03N1_3]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2012230449 0 0 0 0 0 0 0)*b) SecondEncoder03N0_0Even SecondEncoder03N0_0Odd) SecondEncoder03N0_0Join
theorem SecondEncoder03Actual : ConcreteProjection.secondEncoder FinalMessageValues
    (parentIndex (pinnedQueries ⟨3,by omega⟩)) = Second03Value := by
  unfold ConcreteProjection.secondEncoder
  change naturalEval FinalMessageValues (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine16X ⟨9892,by omega⟩)) = _
  rw [SecondEncoder03X]
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (972472573:ZMod AspisCircleGroupOrder.P) = (word 972472573 0 0 0 0 0 0 0) from embedded_scalar_word 972472573,Second03Value]
  simpa only [Nat.one_mul,Nat.zero_add] using SecondEncoder03N0_0
#print axioms SecondEncoder03X
#print axioms SecondEncoder03Actual
end AspisRefine.PinnedArithmetic
