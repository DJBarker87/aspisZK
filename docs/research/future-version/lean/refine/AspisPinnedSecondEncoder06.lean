import AspisPinnedSecondEncoder05
import AspisPinnedNaturalEvalCells
import AspisPinnedScalarHornerCells
import R1NaturalEmbedding
import AspisPinnedFinalCoordinates
import AspisPinnedSecondValue06
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 AspisCircleTensorBinding AspisCircleGroupOrder
open AspisRefine.Pinned
attribute [local irreducible] naturalEval FinalMessageValues word
theorem CirclePower690921472 : (g^(690921472:Nat)).val = (1067566657,1899847978) := by
  exact circle_power_even 345460736 277653751 332074940 1067566657 1899847978 CirclePower345460736 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-33182160331633599) 1067566657 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (184403705408199880) 1899847978 2147483647).mpr (by norm_num))
theorem SecondEncoder06X : AspisV5FriReleasedLineGeometry.storedLine16X ⟨47690,by omega⟩ = (1067566657:ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine16X AspisV5FriReleasedLineGeometry.storedLine16Point AspisV5FriReleasedLineGeometry.line16Point
  change AspisCircleGroupOrder.X (g^(690921472:Int)) = _
  exact circle_nat_coordinate 690921472 1067566657 1899847978 CirclePower690921472
theorem SecondEncoder06Double0 : doubledFactor ((word 1067566657 0 0 0 0 0 0 0)) 1 = (word 702107709 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1067566657 : ZMod AspisCircleGroupOrder.P) 1 = 702107709 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2279397134276311297) 702107709 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1067566657:ZMod AspisCircleGroupOrder.P) = (word 1067566657 0 0 0 0 0 0 0) from embedded_scalar_word 1067566657,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (702107709:ZMod AspisCircleGroupOrder.P) = (word 702107709 0 0 0 0 0 0 0) from embedded_scalar_word 702107709] at hm
  exact hm
theorem SecondEncoder06Double1 : doubledFactor ((word 702107709 0 0 0 0 0 0 0)) 1 = (word 1887284675 0 0 0 0 0 0 0) := by
  have h : doubledFactor (702107709 : ZMod AspisCircleGroupOrder.P) 1 = 1887284675 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (985910470074457361) 1887284675 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (702107709:ZMod AspisCircleGroupOrder.P) = (word 702107709 0 0 0 0 0 0 0) from embedded_scalar_word 702107709,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1887284675:ZMod AspisCircleGroupOrder.P) = (word 1887284675 0 0 0 0 0 0 0) from embedded_scalar_word 1887284675] at hm
  exact hm
theorem SecondEncoder06Double2 : doubledFactor ((word 1887284675 0 0 0 0 0 0 0)) 1 = (word 1383537673 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1887284675 : ZMod AspisCircleGroupOrder.P) 1 = 1383537673 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7123686888979711249) 1383537673 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1887284675:ZMod AspisCircleGroupOrder.P) = (word 1887284675 0 0 0 0 0 0 0) from embedded_scalar_word 1887284675,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1383537673:ZMod AspisCircleGroupOrder.P) = (word 1383537673 0 0 0 0 0 0 0) from embedded_scalar_word 1383537673] at hm
  exact hm
theorem SecondEncoder06Double3 : doubledFactor ((word 1383537673 0 0 0 0 0 0 0)) 1 = (word 421660197 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1383537673 : ZMod AspisCircleGroupOrder.P) 1 = 421660197 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3828352985220509857) 421660197 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1383537673:ZMod AspisCircleGroupOrder.P) = (word 1383537673 0 0 0 0 0 0 0) from embedded_scalar_word 1383537673,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (421660197:ZMod AspisCircleGroupOrder.P) = (word 421660197 0 0 0 0 0 0 0) from embedded_scalar_word 421660197] at hm
  exact hm
theorem SecondEncoder06Double4 : doubledFactor ((word 421660197 0 0 0 0 0 0 0)) 1 = (word 1104292244 0 0 0 0 0 0 0) := by
  have h : doubledFactor (421660197 : ZMod AspisCircleGroupOrder.P) 1 = 1104292244 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (355594643468157617) 1104292244 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (421660197:ZMod AspisCircleGroupOrder.P) = (word 421660197 0 0 0 0 0 0 0) from embedded_scalar_word 421660197,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1104292244:ZMod AspisCircleGroupOrder.P) = (word 1104292244 0 0 0 0 0 0 0) from embedded_scalar_word 1104292244] at hm
  exact hm
theorem SecondEncoder06Double5 : doubledFactor ((word 1104292244 0 0 0 0 0 0 0)) 1 = (word 248713653 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1104292244 : ZMod AspisCircleGroupOrder.P) 1 = 248713653 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2438922720317111071) 248713653 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1104292244:ZMod AspisCircleGroupOrder.P) = (word 1104292244 0 0 0 0 0 0 0) from embedded_scalar_word 1104292244,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (248713653:ZMod AspisCircleGroupOrder.P) = (word 248713653 0 0 0 0 0 0 0) from embedded_scalar_word 248713653] at hm
  exact hm
theorem SecondEncoder06Twice0 : doubledFactor (word 1067566657 0 0 0 0 0 0 0) 2 = (word 1887284675 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder06Double0,SecondEncoder06Double1]
theorem SecondEncoder06Twice2 : doubledFactor (word 1887284675 0 0 0 0 0 0 0) 2 = (word 421660197 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder06Double2,SecondEncoder06Double3]
theorem SecondEncoder06Twice4 : doubledFactor (word 421660197 0 0 0 0 0 0 0) 2 = (word 248713653 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder06Double4,SecondEncoder06Double5]
theorem SecondEncoder06N2_0Even : (word 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200) + (word 421660197 0 0 0 0 0 0 0) * (word 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909) = (word 1513470476 482392043 1948009543 486765269 533875741 422643710 976897828 325665256) := by
  exact scalar_horner_cells 421660197 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909 1513470476 482392043 1948009543 486765269 533875741 422643710 976897828 325665256
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (316917224296801530) 1513470476 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (340731272870210904) 482392043 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (668275079428170494) 1948009543 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (15099849214535774) 486765269 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (574088414499120991) 533875741 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (448276869452649758) 422643710 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (91072892660558468) 976897828 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (776316865577038273) 325665256 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_0Odd : (word 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927) + (word 421660197 0 0 0 0 0 0 0) * (word 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409) = (word 1438390116 678880155 368219804 313135931 659256950 1334433393 154365688 1258167152) := by
  exact scalar_horner_cells 421660197 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409 1438390116 678880155 368219804 313135931 659256950 1334433393 154365688 1258167152
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (549370751925130193) 1438390116 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (394139588652063711) 678880155 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (294675331292646222) 368219804 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (483482778529085742) 313135931 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (251863419719638418) 659256950 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (750453359520353212) 1334433393 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (726131349396387261) 154365688 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (464786509817944500) 1258167152 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_0Join : (word 1513470476 482392043 1948009543 486765269 533875741 422643710 976897828 325665256) + (word 1104292244 0 0 0 0 0 0 0) * (word 1438390116 678880155 368219804 313135931 659256950 1334433393 154365688 1258167152) = (word 1255181357 820310094 834374675 1869219532 611091727 1792127281 1290231869 958806488) := by
  exact scalar_horner_cells 1104292244 1513470476 482392043 1948009543 486765269 533875741 422643710 976897828 325665256 1438390116 678880155 368219804 313135931 659256950 1334433393 154365688 1258167152 1255181357 820310094 834374675 1869219532 611091727 1792127281 1290231869 958806488
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1588403050458530780) 1255181357 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (749682090254409863) 820310094 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (406622275592409719) 834374675 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (345793580407784433) 1869219532 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (728012337221971541) 611091727 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1473604446447147602) 1792127281 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (170464832975021700) 1290231869 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1389384227934834344) 958806488 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_0 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) (word 421660197 0 0 0 0 0 0 0) = (word 1255181357 820310094 834374675 1869219532 611091727 1792127281 1290231869 958806488) := by
  rw [natural_eval_four (n := 1),SecondEncoder06Double4,SecondEncoder06Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1104292244 0 0 0 0 0 0 0)*b) SecondEncoder06N2_0Even SecondEncoder06N2_0Odd) SecondEncoder06N2_0Join
theorem SecondEncoder06N2_4Even : (word 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626) + (word 421660197 0 0 0 0 0 0 0) * (word 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860) = (word 630321776 2126582312 1960546275 593704081 819831256 1345523384 1457214195 688373659) := by
  exact scalar_horner_cells 421660197 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860 630321776 2126582312 1960546275 593704081 819831256 1345523384 1457214195 688373659
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (601806121318865787) 630321776 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (695200979044622066) 2126582312 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1031661694499663) 1960546275 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (639663410415542170) 593704081 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (843552096567678341) 819831256 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (264983289211141357) 1345523384 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (392999333595899220) 1457214195 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (87742791628115046) 688373659 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_4Odd : (word 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811) + (word 421660197 0 0 0 0 0 0 0) * (word 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635) = (word 614508775 1950076075 708845239 146083872 80650148 1390331292 1557015629 1966375770) := by
  exact scalar_horner_cells 421660197 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635 614508775 1950076075 708845239 146083872 80650148 1390331292 1557015629 1966375770
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (530797764186283365) 614508775 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (818003592123746510) 1950076075 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (780222217443626693) 708845239 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (563340771706685755) 146083872 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (30916774538179163) 80650148 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (756338779029023075) 1390331292 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (337004962468043737) 1557015629 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (211090532000636906) 1966375770 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_4Join : (word 630321776 2126582312 1960546275 593704081 819831256 1345523384 1457214195 688373659) + (word 1104292244 0 0 0 0 0 0 0) * (word 614508775 1950076075 708845239 146083872 80650148 1390331292 1557015629 1966375770) = (word 1423200316 1344667089 1706069812 174056740 719585863 1194883497 386422621 713438353) := by
  exact scalar_horner_cells 1104292244 630321776 2126582312 1960546275 593704081 819831256 1345523384 1457214195 688373659 614508775 1950076075 708845239 146083872 80650148 1390331292 1557015629 1966375770 1423200316 1344667089 1706069812 174056740 719585863 1194883497 386422621 713438353
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (678597274732762876) 1423200316 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2153453886959044612) 1344667089 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (782772301584572591) 1706069812 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (161319287416792849) 174056740 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (89061333733683368) 719585863 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1535332063691622632) 1194883497 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1719400284348695671) 386422621 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2171453512288901539) 713438353 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_4 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) (word 421660197 0 0 0 0 0 0 0) = (word 1423200316 1344667089 1706069812 174056740 719585863 1194883497 386422621 713438353) := by
  rw [natural_eval_four (n := 1),SecondEncoder06Double4,SecondEncoder06Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1104292244 0 0 0 0 0 0 0)*b) SecondEncoder06N2_4Even SecondEncoder06N2_4Odd) SecondEncoder06N2_4Join
theorem SecondEncoder06N2_8Even : (word 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522) + (word 421660197 0 0 0 0 0 0 0) * (word 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864) = (word 597291045 562597136 276664874 390978180 873106243 728328016 1459217107 1989916465) := by
  exact scalar_horner_cells 421660197 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864 597291045 562597136 276664874 390978180 873106243 728328016 1459217107 1989916465
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (856822368462559574) 597291045 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (500301810572308831) 562597136 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (155482680369925329) 276664874 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (146731476316799876) 390978180 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (530596573144444344) 873106243 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (476100511849939335) 728328016 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (50375176781820650) 1459217107 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (449774334989295730) 1989916465 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_8Odd : (word 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772) + (word 421660197 0 0 0 0 0 0 0) * (word 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549) = (word 721353398 641903287 1017938174 1015570539 1817067775 549429731 1893815775 719040654) := by
  exact scalar_horner_cells 421660197 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549 721353398 641903287 1017938174 1015570539 1817067775 549429731 1893815775 719040654
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (316620647423099164) 721353398 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (867275730490248538) 641903287 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (494457303285836902) 1017938174 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (108040141666825356) 1015570539 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (626812611797220224) 1817067775 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (474296984037330099) 549429731 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (46416830131570215) 1893815775 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (124368065128824925) 719040654 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_8Join : (word 597291045 562597136 276664874 390978180 873106243 728328016 1459217107 1989916465) + (word 1104292244 0 0 0 0 0 0 0) * (word 721353398 641903287 1017938174 1015570539 1817067775 549429731 1893815775 719040654) = (word 1251089144 37042779 846203708 1333616574 563119682 1261268682 2046427830 1701475659) := by
  exact scalar_horner_cells 1104292244 597291045 562597136 276664874 390978180 873106243 728328016 1459217107 1989916465 721353398 641903287 1017938174 1015570539 1817067775 549429731 1893815775 719040654 1251089144 37042779 846203708 1333616574 563119682 1261268682 2046427830 1701475659
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (796584963191736157) 1251089144 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (708848821794803164) 37042779 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1124101230696387330) 846203708 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1121486669843577696) 1333616574 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2006573851627943343) 563119682 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (606730991294634380) 1261268682 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2091326073356566207) 2046427830 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (794031019322804041) 1701475659 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_8 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) (word 421660197 0 0 0 0 0 0 0) = (word 1251089144 37042779 846203708 1333616574 563119682 1261268682 2046427830 1701475659) := by
  rw [natural_eval_four (n := 1),SecondEncoder06Double4,SecondEncoder06Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1104292244 0 0 0 0 0 0 0)*b) SecondEncoder06N2_8Even SecondEncoder06N2_8Odd) SecondEncoder06N2_8Join
theorem SecondEncoder06N2_12Even : (word 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325) + (word 421660197 0 0 0 0 0 0 0) * (word 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738) = (word 1892117579 949749569 1710189811 76267752 99795127 236919217 1534154718 1548180119) := by
  exact scalar_horner_cells 421660197 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738 1892117579 949749569 1710189811 76267752 99795127 236919217 1534154718 1548180119
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (325052983651977309) 1892117579 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (332732987674186106) 949749569 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (503604983018887379) 1710189811 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (56085826189999458) 76267752 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (691236372165638420) 99795127 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (75698659207232162) 236919217 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (796630107876028965) 1534154718 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (750888996119246711) 1548180119 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_12Odd : (word 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223) + (word 421660197 0 0 0 0 0 0 0) * (word 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288) = (word 2141153435 2009552313 638919360 660898459 1502879246 1606403460 1319863642 767830766) := by
  exact scalar_horner_cells 421660197 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288 2141153435 2009552313 638919360 660898459 1502879246 1606403460 1319863642 767830766
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (441994880208263323) 2141153435 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (239044502770471503) 2009552313 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (177943484926575984) 638919360 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (361635609013055300) 660898459 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (170575374908398402) 1502879246 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (685483503352618570) 1606403460 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (582191946974547039) 1319863642 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (815611538971878959) 767830766 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_12Join : (word 1892117579 949749569 1710189811 76267752 99795127 236919217 1534154718 1548180119) + (word 1104292244 0 0 0 0 0 0 0) * (word 2141153435 2009552313 638919360 660898459 1502879246 1606403460 1319863642 767830766) = (word 746010371 1827543726 567117477 1979305352 1810934316 1529087496 893263507 2035616944) := by
  exact scalar_horner_cells 1104292244 1892117579 949749569 1710189811 76267752 99795127 236919217 1534154718 1548180119 2141153435 2009552313 638919360 660898459 1502879246 1606403460 1319863642 767830766 746010371 1827543726 567117477 1979305352 1810934316 1529087496 893263507 2035616944
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2364459133376575719) 746010371 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2219133034107909941) 1827543726 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (705553695499633651) 567117477 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (729825042421519748) 1979305352 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1659617895126163151) 1810934316 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1773938881849683457) 1529087496 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1457515184532347366) 893263507 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (847909561146559023) 2035616944 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_12 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) (word 421660197 0 0 0 0 0 0 0) = (word 746010371 1827543726 567117477 1979305352 1810934316 1529087496 893263507 2035616944) := by
  rw [natural_eval_four (n := 1),SecondEncoder06Double4,SecondEncoder06Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1104292244 0 0 0 0 0 0 0)*b) SecondEncoder06N2_12Even SecondEncoder06N2_12Odd) SecondEncoder06N2_12Join
theorem SecondEncoder06N1_0Even : (word 1255181357 820310094 834374675 1869219532 611091727 1792127281 1290231869 958806488) + (word 1887284675 0 0 0 0 0 0 0) * (word 1423200316 1344667089 1706069812 174056740 719585863 1194883497 386422621 713438353) = (word 446383765 265843584 2109807220 1342242163 939580166 1797909046 1743957743 252866580) := by
  exact scalar_horner_cells 1887284675 1255181357 820310094 834374675 1869219532 611091727 1792127281 1290231869 958806488 1423200316 1344667089 1706069812 174056740 719585863 1194883497 386422621 713438353 446383765 265843584 2109807220 1342242163 939580166 1797909046 1743957743 252866580
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2685984147097138657) 446383765 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2537769590866871169) 265843584 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3219839411502105775) 2109807220 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (328494619851679032) 1342242163 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1358063372197641252) 939580166 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2255085314090635756) 1797909046 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (729289491976865044) 1743957743 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1346461271132946763) 252866580 2147483647).mpr (by norm_num))
theorem SecondEncoder06N1_0Odd : (word 1251089144 37042779 846203708 1333616574 563119682 1261268682 2046427830 1701475659) + (word 1887284675 0 0 0 0 0 0 0) * (word 746010371 1827543726 567117477 1979305352 1810934316 1529087496 893263507 2035616944) = (word 219742765 1783393955 1648435796 1069563976 859468347 1370648849 1871070561 1733794874) := by
  exact scalar_horner_cells 1887284675 1251089144 37042779 846203708 1333616574 563119682 1261268682 2046427830 1701475659 746010371 1827543726 567117477 1979305352 1810934316 1529087496 893263507 2035616944 219742765 1783393955 1648435796 1069563976 859468347 1370648849 1871070561 1733794874
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1407933941830453569) 219742765 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3449095267009241829) 1783393955 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1070312124112968683) 1648435796 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3735512659308697174) 1069563976 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3417748582581526982) 859468347 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2885823399196192482) 1370648849 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1685842529544283055) 1871070561 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3841788664283008859) 1733794874 2147483647).mpr (by norm_num))
theorem SecondEncoder06N1_0Join : (word 446383765 265843584 2109807220 1342242163 939580166 1797909046 1743957743 252866580) + (word 1383537673 0 0 0 0 0 0 0) * (word 219742765 1783393955 1648435796 1069563976 859468347 1370648849 1871070561 1733794874) = (word 1108638637 283315315 774219642 794139612 167473110 72816137 489850637 1002934345) := by
  exact scalar_horner_cells 1383537673 446383765 265843584 2109807220 1342242163 939580166 1797909046 1743957743 252866580 219742765 1783393955 1648435796 1069563976 859468347 1370648849 1871070561 1733794874 1108638637 283315315 774219642 794139612 167473110 72816137 489850637 1002934345
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (304022394193069610) 1108638637 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2467392722808810299) 283315315 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2280673027397549928) 774219642 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1479782055821910011) 794139612 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1189106837765116697) 167473110 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1896344320843497423) 72816137 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2588696611728702296) 489850637 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2398770525686154782) 1002934345 2147483647).mpr (by norm_num))
theorem SecondEncoder06N1_0 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) (word 1887284675 0 0 0 0 0 0 0) = (word 1108638637 283315315 774219642 794139612 167473110 72816137 489850637 1002934345) := by
  rw [natural_eval_four (n := 4),SecondEncoder06Double2,SecondEncoder06Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+0) = 0+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder06N2_0]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+1) = 4+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder06N2_4]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+2) = 8+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder06N2_8]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+3) = 12+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder06N2_12]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1383537673 0 0 0 0 0 0 0)*b) SecondEncoder06N1_0Even SecondEncoder06N1_0Odd) SecondEncoder06N1_0Join
theorem SecondEncoder06N2_1Even : (word 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410) + (word 421660197 0 0 0 0 0 0 0) * (word 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958) = (word 1916922472 481925967 1689463670 859650603 501784591 1241041431 1207564169 645588064) := by
  exact scalar_horner_cells 421660197 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958 1916922472 481925967 1689463670 859650603 501784591 1241041431 1207564169 645588064
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (522979387415325810) 1916922472 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (283793209280766584) 481925967 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (483160549984181131) 1689463670 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (439163269266852054) 859650603 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (315637580729541285) 501784591 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (538487092003904455) 1241041431 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (344909950354930686) 1207564169 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (144808636893755136) 645588064 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_1Odd : (word 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642) + (word 421660197 0 0 0 0 0 0 0) * (word 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752) = (word 965889297 336025914 1147930140 1476952812 800649725 95516184 2083029347 880252081) := by
  exact scalar_horner_cells 421660197 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752 965889297 336025914 1147930140 1476952812 800649725 95516184 2083029347 880252081
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (247482828264297581) 965889297 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (580919534012574400) 336025914 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (137099282772516856) 1147930140 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (828403294459812380) 1476952812 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (633040910357556040) 800649725 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (573506083067688091) 95516184 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (395806466863014303) 2083029347 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (727908942595979786) 880252081 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_1Join : (word 1916922472 481925967 1689463670 859650603 501784591 1241041431 1207564169 645588064) + (word 1104292244 0 0 0 0 0 0 0) * (word 965889297 336025914 1147930140 1476952812 800649725 95516184 2083029347 880252081) = (word 1337656089 1411651766 38298165 1945998246 715804963 2065194734 304876611 664408689) := by
  exact scalar_horner_cells 1104292244 1916922472 481925967 1689463670 859650603 501784591 1241041431 1207564169 645588064 965889297 336025914 1147930140 1476952812 800649725 95516184 2083029347 880252081 1337656089 1411651766 38298165 1945998246 715804963 2065194734 304876611 664408689
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1066624061156634940) 1337656089 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (371070811095136983) 1411651766 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1267650351945297830) 38298165 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1630987535905240731) 1945998246 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (884151281980017491) 715804963 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (105477782408718327) 2065194734 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2300273153124048837) 304876611 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (972055546458747828) 664408689 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_1 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) (word 421660197 0 0 0 0 0 0 0) = (word 1337656089 1411651766 38298165 1945998246 715804963 2065194734 304876611 664408689) := by
  rw [natural_eval_four (n := 1),SecondEncoder06Double4,SecondEncoder06Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1104292244 0 0 0 0 0 0 0)*b) SecondEncoder06N2_1Even SecondEncoder06N2_1Odd) SecondEncoder06N2_1Join
theorem SecondEncoder06N2_5Even : (word 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055) + (word 421660197 0 0 0 0 0 0 0) * (word 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331) = (word 499927220 765984249 376623293 1683597779 908615713 2110165253 1756510635 125438842) := by
  exact scalar_horner_cells 421660197 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331 499927220 765984249 376623293 1683597779 908615713 2110165253 1756510635 125438842
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (575905673109322339) 499927220 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (213867205680979915) 765984249 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (309722641841396361) 376623293 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (532493001731216051) 1683597779 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (477126824529899390) 908615713 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (28387107403521325) 2110165253 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (654720886158796625) 1756510635 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (733047537348472262) 125438842 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_5Odd : (word 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285) + (word 421660197 0 0 0 0 0 0 0) * (word 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097) = (word 1237852593 1100990399 980254205 422544701 126071816 1077647661 1735531794 28590343) := by
  exact scalar_horner_cells 421660197 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097 1237852593 1100990399 980254205 422544701 126071816 1077647661 1735531794 28590343
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (666620902129500502) 1237852593 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (357209688606353180) 1100990399 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (393616865663954197) 980254205 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (702452640921963348) 422544701 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (81034140199414730) 126071816 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (208694463347866665) 1077647661 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (448507877728929279) 1735531794 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (900719351705125394) 28590343 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_5Join : (word 499927220 765984249 376623293 1683597779 908615713 2110165253 1756510635 125438842) + (word 1104292244 0 0 0 0 0 0 0) * (word 1237852593 1100990399 980254205 422544701 126071816 1077647661 1735531794 28590343) = (word 218620275 812773961 461550745 1713828325 1619981489 1622478455 491304361 28841940) := by
  exact scalar_horner_cells 1104292244 499927220 765984249 376623293 1683597779 908615713 2110165253 1756510635 125438842 1237852593 1100990399 980254205 422544701 126071816 1077647661 1735531794 28590343 218620275 812773961 461550745 1713828325 1619981489 1622478455 491304361 28841940
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1366951018165115912) 218620275 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1215815159100149605) 812773961 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1082487116106509313) 461550745 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (466612837741196823) 1713828325 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (139220129504410817) 1619981489 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1190037955917206537) 1622478455 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1916534301086116371) 491304361 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (31572094153638534) 28841940 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_5 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) (word 421660197 0 0 0 0 0 0 0) = (word 218620275 812773961 461550745 1713828325 1619981489 1622478455 491304361 28841940) := by
  rw [natural_eval_four (n := 1),SecondEncoder06Double4,SecondEncoder06Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1104292244 0 0 0 0 0 0 0)*b) SecondEncoder06N2_5Even SecondEncoder06N2_5Odd) SecondEncoder06N2_5Join
theorem SecondEncoder06N2_9Even : (word 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041) + (word 421660197 0 0 0 0 0 0 0) * (word 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747) = (word 698635921 360969649 1975249094 2114213797 671895398 507201980 1341956597 748424252) := by
  exact scalar_horner_cells 421660197 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747 698635921 360969649 1975249094 2114213797 671895398 507201980 1341956597 748424252
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (387650444993882756) 698635921 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (210670113226690301) 360969649 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (816503901239004373) 1975249094 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (285015118370779179) 2114213797 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (455708563279859290) 671895398 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (241838487014534167) 507201980 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (549724955633949207) 1341956597 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (662754007293814200) 748424252 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_9Odd : (word 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742) + (word 421660197 0 0 0 0 0 0 0) * (word 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285) = (word 975034332 135269744 892286243 1673431890 1703302235 1878190770 332358466 2110341605) := by
  exact scalar_horner_cells 421660197 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285 975034332 135269744 892286243 1673431890 1703302235 1878190770 332358466 2110341605
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (789573042261169885) 975034332 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (719239971274853261) 135269744 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (140089196081303648) 892286243 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (109928768292877327) 1673431890 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (834849836583509338) 1703302235 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (542349217426131768) 1878190770 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (860109504236220719) 332358466 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (753782236974501887) 2110341605 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_9Join : (word 698635921 360969649 1975249094 2114213797 671895398 507201980 1341956597 748424252) + (word 1104292244 0 0 0 0 0 0 0) * (word 975034332 135269744 892286243 1673431890 1703302235 1878190770 332358466 2110341605) = (word 382857526 1257770552 1503168440 2064354512 1595051829 802596025 857435443 336366627) := by
  exact scalar_horner_cells 1104292244 698635921 360969649 1975249094 2114213797 671895398 507201980 1341956597 748424252 975034332 135269744 892286243 1673431890 1703302235 1878190770 332358466 2110341605 382857526 1257770552 1503168440 2064354512 1595051829 802596025 857435443 336366627
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1076722851159956929) 382857526 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (149377329508035185) 1257770552 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (985344779548048386) 1503168440 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1847957859103474957) 2064354512 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1880943447970260738) 1595051829 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2074071500570589860) 802596025 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (367020877573494301) 857435443 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2330433867340435872) 336366627 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_9 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) (word 421660197 0 0 0 0 0 0 0) = (word 382857526 1257770552 1503168440 2064354512 1595051829 802596025 857435443 336366627) := by
  rw [natural_eval_four (n := 1),SecondEncoder06Double4,SecondEncoder06Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1104292244 0 0 0 0 0 0 0)*b) SecondEncoder06N2_9Even SecondEncoder06N2_9Odd) SecondEncoder06N2_9Join
theorem SecondEncoder06N2_13Even : (word 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509) + (word 421660197 0 0 0 0 0 0 0) * (word 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963) = (word 1781818685 164909065 1096685626 400236509 1488664662 1840680474 225563781 320006281) := by
  exact scalar_horner_cells 421660197 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963 1781818685 164909065 1096685626 400236509 1488664662 1840680474 225563781 320006281
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (825688261254547211) 1781818685 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (773514893178185892) 164909065 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (702306642772879331) 1096685626 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (798916874030971529) 400236509 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (799598926663105117) 1488664662 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (279362857386479623) 1840680474 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (136794115833977209) 225563781 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (685111787679311220) 320006281 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_13Odd : (word 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964) + (word 421660197 0 0 0 0 0 0 0) * (word 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140) = (word 1393856008 34676769 1784341125 47318332 1950363355 856623789 1010317565 563577667) := by
  exact scalar_horner_cells 421660197 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140 1393856008 34676769 1784341125 47318332 1950363355 856623789 1010317565 563577667
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (160207873507472796) 1393856008 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (238434347004392084) 34676769 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (500291332073855460) 1784341125 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (469676685353600082) 47318332 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (863336868832988734) 1950363355 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (499876022841193853) 856623789 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (100707588813661940) 1010317565 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (475895457061671544) 563577667 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_13Join : (word 1781818685 164909065 1096685626 400236509 1488664662 1840680474 225563781 320006281) + (word 1104292244 0 0 0 0 0 0 0) * (word 1393856008 34676769 1784341125 47318332 1950363355 856623789 1010317565 563577667) = (word 1914610355 922895154 419111118 1690831536 465885390 608823246 2056566918 65838698) := by
  exact scalar_horner_cells 1104292244 1781818685 164909065 1096685626 400236509 1488664662 1840680474 225563781 320006281 1393856008 34676769 1784341125 47318332 1950363355 856623789 1010317565 563577667 1914610355 922895154 419111118 1690831536 465885390 608823246 2056566918 65838698
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1539224380669020637) 1914610355 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (38293287218588701) 922895154 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1970434066084420126) 419111118 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (52253267426853517) 1690831536 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2153771127396983282) 465885390 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (945963008059272990) 608823246 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1115685851232029641) 2056566918 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (622354446879721029) 65838698 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_13 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) (word 421660197 0 0 0 0 0 0 0) = (word 1914610355 922895154 419111118 1690831536 465885390 608823246 2056566918 65838698) := by
  rw [natural_eval_four (n := 1),SecondEncoder06Double4,SecondEncoder06Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1104292244 0 0 0 0 0 0 0)*b) SecondEncoder06N2_13Even SecondEncoder06N2_13Odd) SecondEncoder06N2_13Join
theorem SecondEncoder06N1_1Even : (word 1337656089 1411651766 38298165 1945998246 715804963 2065194734 304876611 664408689) + (word 1887284675 0 0 0 0 0 0 0) * (word 218620275 812773961 461550745 1713828325 1619981489 1622478455 491304361 28841940) = (word 11609434 602095708 29735107 1001846387 305345985 1960914772 1083375796 1123369443) := by
  exact scalar_horner_cells 1887284675 1337656089 1411651766 38298165 1945998246 715804963 2065194734 304876611 664408689 218620275 812773961 461550745 1713828325 1619981489 1622478455 491304361 28841940 11609434 602095708 29735107 1001846387 305345985 1960914772 1083375796 1123369443
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (412598695989441714) 11609434 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1533935842245999441) 602095708 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (871077647811631040) 29735107 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3234481935299417621) 1001846387 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3057366238689186038) 305345985 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3062078725704371859) 1960914772 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (927231191580844286) 1083375796 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (54432952023678189) 1123369443 2147483647).mpr (by norm_num))
theorem SecondEncoder06N1_1Odd : (word 382857526 1257770552 1503168440 2064354512 1595051829 802596025 857435443 336366627) + (word 1887284675 0 0 0 0 0 0 0) * (word 1914610355 922895154 419111118 1690831536 465885390 608823246 2056566918 65838698) = (word 1573695938 417072381 1352138366 2133237349 562326466 893565159 943654495 898350564) := by
  exact scalar_horner_cells 1887284675 382857526 1257770552 1503168440 2064354512 1595051829 802596025 857435443 336366627 1914610355 922895154 419111118 1690831536 465885390 608823246 2056566918 65838698 1573695938 417072381 1352138366 2133237349 562326466 893565159 943654495 898350564
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3613414781970667151) 1573695938 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1741765882033735502) 417072381 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (790981991626685090) 1352138366 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3191080447963865312) 2133237349 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (879258358448450079) 562326466 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1149022782762151075) 893565159 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3881327228310817093) 943654495 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (124256366093719777) 898350564 2147483647).mpr (by norm_num))
theorem SecondEncoder06N1_1Join : (word 11609434 602095708 29735107 1001846387 305345985 1960914772 1083375796 1123369443) + (word 1383537673 0 0 0 0 0 0 0) * (word 1573695938 417072381 1352138366 2133237349 562326466 893565159 943654495 898350564) = (word 837879781 2143956593 1399968047 977511226 208289039 874791322 669144330 1562327090) := by
  exact scalar_horner_cells 1383537673 11609434 602095708 29735107 1001846387 305345985 1960914772 1083375796 1123369443 1573695938 417072381 1352138366 2133237349 562326466 893565159 943654495 898350564 837879781 2143956593 1399968047 977511226 208289039 874791322 669144330 1562327090
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2177267616081681708) 837879781 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (577035352083405121) 2143956593 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1870734368499397425) 1399968047 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2951414238793995264) 977511226 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (777999850541299603) 208289039 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1236281062717649779) 874791322 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1305581545211665931) 669144330 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1242901849978167015) 1562327090 2147483647).mpr (by norm_num))
theorem SecondEncoder06N1_1 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) (word 1887284675 0 0 0 0 0 0 0) = (word 837879781 2143956593 1399968047 977511226 208289039 874791322 669144330 1562327090) := by
  rw [natural_eval_four (n := 4),SecondEncoder06Double2,SecondEncoder06Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+0) = 1+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder06N2_1]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+1) = 5+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder06N2_5]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+2) = 9+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder06N2_9]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+3) = 13+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder06N2_13]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1383537673 0 0 0 0 0 0 0)*b) SecondEncoder06N1_1Even SecondEncoder06N1_1Odd) SecondEncoder06N1_1Join
theorem SecondEncoder06N2_2Even : (word 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473) + (word 421660197 0 0 0 0 0 0 0) * (word 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432) = (word 1171020427 350938307 193048021 299166669 1556623103 1583432639 812177954 295660708) := by
  exact scalar_horner_cells 421660197 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432 1171020427 350938307 193048021 299166669 1556623103 1583432639 812177954 295660708
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (510914052593948492) 1171020427 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (846313431503829401) 350938307 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (839428652460748290) 193048021 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (748096533837209634) 299166669 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (74182872079602980) 1556623103 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (542871074984947460) 1583432639 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (270550257780554261) 812177954 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (447669223795362577) 295660708 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_2Odd : (word 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874) + (word 421660197 0 0 0 0 0 0 0) * (word 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147) = (word 1449556257 150919211 933804106 136501746 1483186823 1373664210 31185397 2043674514) := by
  exact scalar_horner_cells 421660197 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147 1449556257 150919211 933804106 136501746 1483186823 1373664210 31185397 2043674514
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (729316814116904339) 1449556257 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (833194097222001903) 150919211 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (196938345298879367) 933804106 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (784491581865243666) 136501746 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (300520426412461839) 1483186823 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (382666857678729437) 1373664210 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (270715469358976355) 31185397 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (543482107557204833) 2043674514 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_2Join : (word 1171020427 350938307 193048021 299166669 1556623103 1583432639 812177954 295660708) + (word 1104292244 0 0 0 0 0 0 0) * (word 1449556257 150919211 933804106 136501746 1483186823 1373664210 31185397 2043674514) = (word 217092178 1539633003 1373840149 429243444 1491962706 621757647 2052704960 1144336293) := by
  exact scalar_horner_cells 1104292244 1171020427 350938307 193048021 299166669 1556623103 1583432639 812177954 295660708 1449556257 150919211 933804106 136501746 1483186823 1373664210 31185397 2043674514 217092178 1539633003 1373840149 429243444 1491962706 621757647 2052704960 1144336293
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1600733733017791135) 217092178 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (166658914528837791) 1539633003 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1031192631864201885) 1373840149 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (150737819699424693) 429243444 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1637871706598523915) 1491962706 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1516926734546819879) 621757647 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (34437792845338822) 2052704960 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2256813915366330124) 1144336293 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_2 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) (word 421660197 0 0 0 0 0 0 0) = (word 217092178 1539633003 1373840149 429243444 1491962706 621757647 2052704960 1144336293) := by
  rw [natural_eval_four (n := 1),SecondEncoder06Double4,SecondEncoder06Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1104292244 0 0 0 0 0 0 0)*b) SecondEncoder06N2_2Even SecondEncoder06N2_2Odd) SecondEncoder06N2_2Join
theorem SecondEncoder06N2_6Even : (word 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071) + (word 421660197 0 0 0 0 0 0 0) * (word 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243) = (word 692612750 391927658 1139981238 140462731 100242014 1742138676 2096503302 307415160) := by
  exact scalar_horner_cells 421660197 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243 692612750 391927658 1139981238 140462731 100242014 1742138676 2096503302 307415160
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (590490716512501299) 692612750 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (178229435012084214) 391927658 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (737136495403274301) 1139981238 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (43538489474150014) 140462731 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (45144126449569198) 100242014 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (497395435301287982) 1742138676 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (465201432414168461) 2096503302 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (339200853441813942) 307415160 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_6Odd : (word 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363) + (word 421660197 0 0 0 0 0 0 0) * (word 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641) = (word 1665589257 39473308 1236712721 1173122159 1105535228 1221812276 1704081365 429641982) := by
  exact scalar_horner_cells 421660197 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641 1665589257 39473308 1236712721 1173122159 1105535228 1221812276 1704081365 429641982
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (854542989585742693) 1665589257 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (569125285091241919) 39473308 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (272530528037915373) 1236712721 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (80741602434136145) 1173122159 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (568110434777855520) 1105535228 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (842420607163407884) 1221812276 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (896040065970698355) 1704081365 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (649656353888123640) 429641982 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_6Join : (word 692612750 391927658 1139981238 140462731 100242014 1742138676 2096503302 307415160) + (word 1104292244 0 0 0 0 0 0 0) * (word 1665589257 39473308 1236712721 1173122159 1105535228 1221812276 1704081365 429641982) = (word 731013902 665429881 884577869 409902944 2102627359 546162833 912556903 1348957541) := by
  exact scalar_horner_cells 1104292244 692612750 391927658 1139981238 140462731 100242014 1742138676 2096503302 307415160 1665589257 39473308 1236712721 1173122159 1105535228 1221812276 1704081365 429641982 731013902 665429881 884577869 409902944 2102627359 546162833 912556903 1348957541
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1839297298887435458) 731013902 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (43590068261350810) 665429881 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1365692266996417162) 884577869 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1295469701588697527) 409902944 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1220833977849413646) 2102627359 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1349237821752926020) 546162833 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1881803836610936362) 912556903 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (474450308726802768) 1348957541 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_6 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) (word 421660197 0 0 0 0 0 0 0) = (word 731013902 665429881 884577869 409902944 2102627359 546162833 912556903 1348957541) := by
  rw [natural_eval_four (n := 1),SecondEncoder06Double4,SecondEncoder06Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1104292244 0 0 0 0 0 0 0)*b) SecondEncoder06N2_6Even SecondEncoder06N2_6Odd) SecondEncoder06N2_6Join
theorem SecondEncoder06N2_10Even : (word 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547) + (word 421660197 0 0 0 0 0 0 0) * (word 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058) = (word 1064816089 555763159 347948894 501164917 882141180 1605954478 634843791 1726903668) := by
  exact scalar_horner_cells 421660197 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058 1064816089 555763159 347948894 501164917 882141180 1605954478 634843791 1726903668
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (454360229557789032) 1064816089 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (786579305756576363) 555763159 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (682115865483578838) 347948894 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (79850061041224971) 501164917 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (580928397223700835) 882141180 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (564480197924883503) 1605954478 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (95885031656760500) 634843791 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (608830545719751973) 1726903668 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_10Odd : (word 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010) + (word 421660197 0 0 0 0 0 0 0) * (word 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762) = (word 1003267633 659546021 837158053 427559000 2013113994 1219003489 537691457 16232454) := by
  exact scalar_horner_cells 421660197 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762 1003267633 659546021 837158053 427559000 2013113994 1219003489 537691457 16232454
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (388888289232383620) 1003267633 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (558696308405049595) 659546021 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (527014024924453816) 837158053 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (381314839683178673) 427559000 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (891332968956584273) 2013113994 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (548183796691857373) 1219003489 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (42173227142798490) 537691457 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (855545910044175124) 16232454 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_10Join : (word 1064816089 555763159 347948894 501164917 882141180 1605954478 634843791 1726903668) + (word 1104292244 0 0 0 0 0 0 0) * (word 1003267633 659546021 837158053 427559000 2013113994 1219003489 537691457 16232454) = (word 2086131391 347085213 309927859 1949624918 689520531 1011342351 255352770 213683453) := by
  exact scalar_horner_cells 1104292244 1064816089 555763159 347948894 501164917 882141180 1605954478 634843791 1726903668 1003267633 659546021 837158053 427559000 2013113994 1219003489 537691457 16232454 2086131391 347085213 309927859 1949624918 689520531 1011342351 255352770 213683453
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1107900666842954541) 2086131391 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (728331556107124283) 347085213 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (924467145277989826) 309927859 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (472150088053560917) 1949624918 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2223066170744203716) 689520531 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1346136099917593794) 1011342351 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (593768506265003299) 255352770 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (17925374780190444) 213683453 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_10 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) (word 421660197 0 0 0 0 0 0 0) = (word 2086131391 347085213 309927859 1949624918 689520531 1011342351 255352770 213683453) := by
  rw [natural_eval_four (n := 1),SecondEncoder06Double4,SecondEncoder06Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1104292244 0 0 0 0 0 0 0)*b) SecondEncoder06N2_10Even SecondEncoder06N2_10Odd) SecondEncoder06N2_10Join
theorem SecondEncoder06N2_14Even : (word 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597) + (word 421660197 0 0 0 0 0 0 0) * (word 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208) = (word 821726006 554620241 323212002 1439108884 315036244 1583649362 668375721 1907430388) := by
  exact scalar_horner_cells 421660197 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208 821726006 554620241 323212002 1439108884 315036244 1583649362 668375721 1907430388
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (423560168445900737) 821726006 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (431188515424243194) 554620241 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (660164410025775825) 323212002 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (604086992426419006) 1439108884 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (614445511817636980) 315036244 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (66843711451536978) 1583649362 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (680240232111879395) 668375721 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (411863431696784573) 1907430388 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_14Odd : (word 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824) + (word 421660197 0 0 0 0 0 0 0) * (word 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825) = (word 286031538 979935138 762439553 7135276 275633177 56379456 1947971670 632401424) := by
  exact scalar_horner_cells 421660197 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825 286031538 979935138 762439553 7135276 275633177 56379456 1947971670 632401424
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (360496574721884991) 286031538 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (396809656303165203) 979935138 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (431375750436277142) 762439553 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (591331193681819391) 7135276 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (447035928700351099) 275633177 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (405053527272862765) 56379456 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (649603636830403125) 1947971670 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (780524997529024349) 632401424 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_14Join : (word 821726006 554620241 323212002 1439108884 315036244 1583649362 668375721 1907430388) + (word 1104292244 0 0 0 0 0 0 0) * (word 286031538 979935138 762439553 7135276 275633177 56379456 1947971670 632401424) = (word 893821566 1510545576 1466025896 351252766 120746243 495646849 1867973905 499934041) := by
  exact scalar_horner_cells 1104292244 821726006 554620241 323212002 1439108884 315036244 1583649362 668375721 1907430388 286031538 979935138 762439553 7135276 275633177 56379456 1947971670 632401424 893821566 1510545576 1466025896 351252766 120746243 495646849 1867973905 499934041
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (315862409774517278) 893821566 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1082134773071089913) 1510545576 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (841956085219938934) 1466025896 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7879431384708228) 351252766 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (304379579865215432) 120746243 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (62259397565388626) 495646849 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2151130007381103201) 1867973905 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (698355989525185844) 499934041 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_14 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) (word 421660197 0 0 0 0 0 0 0) = (word 893821566 1510545576 1466025896 351252766 120746243 495646849 1867973905 499934041) := by
  rw [natural_eval_four (n := 1),SecondEncoder06Double4,SecondEncoder06Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1104292244 0 0 0 0 0 0 0)*b) SecondEncoder06N2_14Even SecondEncoder06N2_14Odd) SecondEncoder06N2_14Join
theorem SecondEncoder06N1_2Even : (word 217092178 1539633003 1373840149 429243444 1491962706 621757647 2052704960 1144336293) + (word 1887284675 0 0 0 0 0 0 0) * (word 731013902 665429881 884577869 409902944 2102627359 546162833 912556903 1348957541) = (word 1317230787 287091110 667013392 1592118010 780755524 1023544936 1053743151 911431036) := by
  exact scalar_horner_cells 1887284675 217092178 1539633003 1373840149 429243444 1491962706 621757647 2052704960 1144336293 731013902 665429881 884577869 409902944 2102627359 546162833 912556903 1348957541 1317230787 287091110 667013392 1592118010 780755524 1023544936 1053743151 911431036
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1379631334673644028) 1317230787 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1255855618238006678) 287091110 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1669450257381697724) 667013392 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (773603544877826644) 1592118010 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3968256393368386031) 780755524 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1030764745397241922) 1023544936 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1722254660150066485) 1053743151 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2545866895499320468) 911431036 2147483647).mpr (by norm_num))
theorem SecondEncoder06N1_2Odd : (word 2086131391 347085213 309927859 1949624918 689520531 1011342351 255352770 213683453) + (word 1887284675 0 0 0 0 0 0 0) * (word 893821566 1510545576 1466025896 351252766 120746243 495646849 1867973905 499934041) = (word 1934417973 678413892 2142508922 260465578 1068404678 134606485 2014588740 1798600642) := by
  exact scalar_horner_cells 1887284675 2086131391 347085213 309927859 1949624918 689520531 1011342351 255352770 213683453 893821566 1510545576 1466025896 351252766 120746243 495646849 1867973905 499934041 1934417973 678413892 2142508922 260465578 1068404678 134606485 2014588740 1798600642
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1686895745782432441) 1934417973 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2850829516820933013) 678413892 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2766808206983871659) 2142508922 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (662913964272785968) 260465578 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (227882534667246556) 1068404678 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (935426703341081426) 134606485 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3525398524461758645) 2014588740 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (943517854303805128) 1798600642 2147483647).mpr (by norm_num))
theorem SecondEncoder06N1_2Join : (word 1317230787 287091110 667013392 1592118010 780755524 1023544936 1053743151 911431036) + (word 1383537673 0 0 0 0 0 0 0) * (word 1934417973 678413892 2142508922 260465578 1068404678 134606485 2014588740 1798600642) = (word 1101566204 1113804243 665071819 1871474212 1836527249 1371406786 984128748 1283727945) := by
  exact scalar_horner_cells 1383537673 1317230787 287091110 667013392 1592118010 780755524 1023544936 1053743151 911431036 1934417973 678413892 2142508922 260465578 1068404678 134606485 2014588740 1798600642 1101566204 1113804243 665071819 1871474212 1836527249 1371406786 984128748 1283727945
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2676340142291027616) 1101566204 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (938611177755644426) 1113804243 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2964241808992631898) 665071819 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (360363941274838004) 1871474212 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1478178122803189818) 1836527249 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (186233144051154341) 1371406786 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2787259418445345171) 984128748 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2488431747800417102) 1283727945 2147483647).mpr (by norm_num))
theorem SecondEncoder06N1_2 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) (word 1887284675 0 0 0 0 0 0 0) = (word 1101566204 1113804243 665071819 1871474212 1836527249 1371406786 984128748 1283727945) := by
  rw [natural_eval_four (n := 4),SecondEncoder06Double2,SecondEncoder06Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+0) = 2+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder06N2_2]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+1) = 6+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder06N2_6]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+2) = 10+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder06N2_10]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+3) = 14+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder06N2_14]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1383537673 0 0 0 0 0 0 0)*b) SecondEncoder06N1_2Even SecondEncoder06N1_2Odd) SecondEncoder06N1_2Join
theorem SecondEncoder06N2_3Even : (word 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197) + (word 421660197 0 0 0 0 0 0 0) * (word 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545) = (word 412358626 1949159884 351992132 731088070 506709177 621348678 1453097798 289189044) := by
  exact scalar_horner_cells 421660197 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545 412358626 1949159884 351992132 731088070 506709177 621348678 1453097798 289189044
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (318786977077590464) 412358626 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (796437496187767407) 1949159884 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (831756492412878085) 351992132 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (873079852743780806) 731088070 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (280858524725552651) 506709177 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (604467508531038024) 621348678 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (452381244308465302) 1453097798 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (408065259503956562) 289189044 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_3Odd : (word 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592) + (word 421660197 0 0 0 0 0 0 0) * (word 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735) = (word 1832173935 1993912022 1942572045 1290660664 1045455383 895189127 2116271217 1303597008) := by
  exact scalar_horner_cells 421660197 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735 1832173935 1993912022 1942572045 1290660664 1045455383 895189127 2116271217 1303597008
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (520088850719395156) 1832173935 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (324813429805465255) 1993912022 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (124972207189348591) 1942572045 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (55115937890061290) 1290660664 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (685662783316456641) 1045455383 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (75613024660110653) 895189127 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (424496575689753004) 2116271217 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (766601319823460387) 1303597008 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_3Join : (word 412358626 1949159884 351992132 731088070 506709177 621348678 1453097798 289189044) + (word 1104292244 0 0 0 0 0 0 0) * (word 1832173935 1993912022 1942572045 1290660664 1045455383 895189127 2116271217 1303597008) = (word 1111804751 1545360999 767384132 323656172 1917537011 1991444234 50515687 625197800) := by
  exact scalar_horner_cells 1104292244 412358626 1949159884 351992132 731088070 506709177 621348678 1453097798 289189044 1832173935 1993912022 1942572045 1290660664 1045455383 895189127 2116271217 1303597008 1111804751 1545360999 767384132 323656172 1917537011 1991444234 50515687 625197800
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2023255466491818766) 1111804751 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2201861583062117252) 1545360999 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2145167243056711112) 767384132 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1425266561622178086) 323656172 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1154488271401658629) 1917537011 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (988550410480579666) 1991444234 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2336981892586638746) 50515687 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1439552065525194996) 625197800 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_3 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) (word 421660197 0 0 0 0 0 0 0) = (word 1111804751 1545360999 767384132 323656172 1917537011 1991444234 50515687 625197800) := by
  rw [natural_eval_four (n := 1),SecondEncoder06Double4,SecondEncoder06Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1104292244 0 0 0 0 0 0 0)*b) SecondEncoder06N2_3Even SecondEncoder06N2_3Odd) SecondEncoder06N2_3Join
theorem SecondEncoder06N2_7Even : (word 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856) + (word 421660197 0 0 0 0 0 0 0) * (word 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086) = (word 1566058393 1096061110 1628744666 1661818255 956605754 345618778 990285022 980590597) := by
  exact scalar_horner_cells 421660197 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086 1566058393 1096061110 1628744666 1661818255 956605754 345618778 990285022 980590597
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (570545677399109391) 1566058393 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (308593525724012636) 1096061110 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (28319012363138015) 1628744666 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (683030862334794665) 1661818255 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (99625325721338833) 956605754 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (532784192733319309) 345618778 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (351202721468455639) 990285022 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (324397985195729798) 980590597 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_7Odd : (word 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752) + (word 421660197 0 0 0 0 0 0 0) * (word 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067) = (word 485307778 1592442349 699414071 889515989 1019938538 2014771084 2103222632 289149120) := by
  exact scalar_horner_cells 421660197 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067 485307778 1592442349 699414071 889515989 1019938538 2014771084 2103222632 289149120
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (380794695579303934) 485307778 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (604736679397413969) 1592442349 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (850222442647848090) 699414071 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (240569494212679289) 889515989 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (396051751382083834) 1019938538 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (311697679894722758) 2014771084 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (389538333632285519) 2103222632 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (384311253542198951) 289149120 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_7Join : (word 1566058393 1096061110 1628744666 1661818255 956605754 345618778 990285022 980590597) + (word 1104292244 0 0 0 0 0 0 0) * (word 485307778 1592442349 699414071 889515989 1019938538 2014771084 2103222632 289149120) = (word 160488575 1672372001 959496402 1095674064 397871324 169810096 439640999 1446501291) := by
  exact scalar_horner_cells 1104292244 1566058393 1096061110 1628744666 1661818255 956605754 345618778 990285022 980590597 485307778 1592442349 699414071 889515989 1019938538 2014771084 2103222632 289149120 160488575 1672372001 959496402 1095674064 397871324 169810096 439640999 1446501291
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (535921616764332225) 160488575 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1758521736113902266) 1672372001 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (772357535578509990) 959496402 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (982285609228507571) 1095674064 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1126310217826705026) 397871324 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2224896081842291274) 169810096 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2322572440913151230) 439640999 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (319305131556015877) 1446501291 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_7 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) (word 421660197 0 0 0 0 0 0 0) = (word 160488575 1672372001 959496402 1095674064 397871324 169810096 439640999 1446501291) := by
  rw [natural_eval_four (n := 1),SecondEncoder06Double4,SecondEncoder06Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1104292244 0 0 0 0 0 0 0)*b) SecondEncoder06N2_7Even SecondEncoder06N2_7Odd) SecondEncoder06N2_7Join
theorem SecondEncoder06N2_11Even : (word 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563) + (word 421660197 0 0 0 0 0 0 0) * (word 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138) = (word 1666913313 995896662 3352964 1805481003 476335347 1350814268 874102906 2046513329) := by
  exact scalar_horner_cells 421660197 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138 1666913313 995896662 3352964 1805481003 476335347 1350814268 874102906 2046513329
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (565008850477675269) 1666913313 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (452792987333354417) 995896662 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (219603303390693743) 3352964 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (805767590935798134) 1805481003 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (252511182209030601) 476335347 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (524587177790955448) 1350814268 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (851770656125456046) 874102906 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (858945915558568749) 2046513329 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_11Odd : (word 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091) + (word 421660197 0 0 0 0 0 0 0) * (word 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183) = (word 2003152637 400792931 856975294 1740137366 1546026015 1556239253 603889445 1852890665) := by
  exact scalar_horner_cells 421660197 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183 2003152637 400792931 856975294 1740137366 1546026015 1556239253 603889445 1852890665
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (587187690405459662) 2003152637 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (195202409179946566) 400792931 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (153036656274113456) 856975294 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (711271468519555155) 1740137366 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (33648924958352662) 1546026015 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (764133781908804693) 1556239253 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (184630974454087004) 603889445 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (55411288320714142) 1852890665 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_11Join : (word 1666913313 995896662 3352964 1805481003 476335347 1350814268 874102906 2046513329) + (word 1104292244 0 0 0 0 0 0 0) * (word 2003152637 400792931 856975294 1740137366 1546026015 1556239253 603889445 1852890665) = (word 958033886 1235670191 1052560412 1720449962 1817566713 623637701 1319572765 1178400579) := by
  exact scalar_horner_cells 1104292244 1666913313 995896662 3352964 1805481003 476335347 1350814268 874102906 2046513329 2003152637 400792931 856975294 1740137366 1546026015 1556239253 603889445 1852890665 958033886 1235670191 1052560412 1720449962 1817566713 623637701 1319572765 1178400579
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2212065922254160741) 958033886 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (442592526149223826) 1235670191 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (946351170467172700) 1052560412 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1921620198573870307) 1720449962 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1707264537863063007) 1817566713 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1718542938247068000) 623637701 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (666870431221067486) 1319572765 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2046132792386015589) 1178400579 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_11 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) (word 421660197 0 0 0 0 0 0 0) = (word 958033886 1235670191 1052560412 1720449962 1817566713 623637701 1319572765 1178400579) := by
  rw [natural_eval_four (n := 1),SecondEncoder06Double4,SecondEncoder06Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1104292244 0 0 0 0 0 0 0)*b) SecondEncoder06N2_11Even SecondEncoder06N2_11Odd) SecondEncoder06N2_11Join
theorem SecondEncoder06N2_15Even : (word 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518) + (word 421660197 0 0 0 0 0 0 0) * (word 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376) = (word 2143409888 1914588585 846710087 1493684993 1184020656 1289549824 1990801781 1332554519) := by
  exact scalar_horner_cells 421660197 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376 2143409888 1914588585 846710087 1493684993 1184020656 1289549824 1990801781 1332554519
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (747811152284635729) 2143409888 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (780557625530260381) 1914588585 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (685159964854151824) 846710087 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (383575080172674048) 1493684993 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (877812168420326824) 1184020656 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (442688662603528708) 1289549824 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (617533405999227581) 1990801781 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (39781691364114590) 1332554519 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_15Odd : (word 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715) + (word 421660197 0 0 0 0 0 0 0) * (word 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641) = (word 2141581190 1084831820 1711417164 817202559 1840462005 1498607997 1980579312 369338731) := by
  exact scalar_horner_cells 421660197 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641 2141581190 1084831820 1711417164 817202559 1840462005 1498607997 1980579312 369338731
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (13589373149077658) 2141581190 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (865407733692899533) 1084831820 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (663328758632606545) 1711417164 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (807693945055904453) 817202559 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (134051828076296667) 1840462005 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (92500815188701053) 1498607997 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (495565021410757227) 1980579312 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (483940944221375992) 369338731 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_15Join : (word 2143409888 1914588585 846710087 1493684993 1184020656 1289549824 1990801781 1332554519) + (word 1104292244 0 0 0 0 0 0 0) * (word 2141581190 1084831820 1711417164 817202559 1840462005 1498607997 1980579312 369338731) = (word 580689839 160374482 1087258071 1855225561 405249740 1022779646 1355875772 1338327332) := by
  exact scalar_horner_cells 1104292244 2143409888 1914588585 846710087 1493684993 1184020656 1289549824 1990801781 1332554519 2141581190 1084831820 1711417164 817202559 1840462005 1498607997 1980579312 369338731 580689839 160374482 1087258071 1855225561 405249740 1022779646 1355875772 1338327332
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2364931500156700248) 580689839 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1197971366784992665) 160374482 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1889904701300386103) 1087258071 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (902430449174337389) 1855225561 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2032407918682209876) 405249740 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1654901189173025092) 1022779646 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2187138374859257909) 1355875772 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (407857897384656883) 1338327332 2147483647).mpr (by norm_num))
theorem SecondEncoder06N2_15 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) (word 421660197 0 0 0 0 0 0 0) = (word 580689839 160374482 1087258071 1855225561 405249740 1022779646 1355875772 1338327332) := by
  rw [natural_eval_four (n := 1),SecondEncoder06Double4,SecondEncoder06Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1104292244 0 0 0 0 0 0 0)*b) SecondEncoder06N2_15Even SecondEncoder06N2_15Odd) SecondEncoder06N2_15Join
theorem SecondEncoder06N1_3Even : (word 1111804751 1545360999 767384132 323656172 1917537011 1991444234 50515687 625197800) + (word 1887284675 0 0 0 0 0 0 0) * (word 160488575 1672372001 959496402 1095674064 397871324 169810096 439640999 1446501291) = (word 856275055 1525648482 1761276977 557757323 1542924088 1189538512 802497546 1871129846) := by
  exact scalar_horner_cells 1887284675 1111804751 1545360999 767384132 323656172 1917537011 1991444234 50515687 625197800 160488575 1672372001 959496402 1095674064 397871324 169810096 439640999 1446501291 856275055 1525648482 1761276977 557757323 1542924088 1189538512 802497546 1871129846
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (302887629221892876) 856275055 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3156242049931745674) 1525648482 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1810842855979623482) 1761276977 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2067848870105825372) 557757323 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (750896454324696711) 1542924088 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (320479993832523034) 1189538512 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (829727719964906012) 802497546 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2729959719497213225) 1871129846 2147483647).mpr (by norm_num))
theorem SecondEncoder06N1_3Odd : (word 958033886 1235670191 1052560412 1720449962 1817566713 623637701 1319572765 1178400579) + (word 1887284675 0 0 0 0 0 0 0) * (word 580689839 160374482 1087258071 1855225561 405249740 1022779646 1355875772 1338327332) = (word 355425493 1047516763 1989101919 1015333397 2007634379 1174203514 1922088491 724686235) := by
  exact scalar_horner_cells 1887284675 958033886 1235670191 1052560412 1720449962 1817566713 623637701 1319572765 1178400579 580689839 160374482 1087258071 1855225561 405249740 1022779646 1355875772 1338327332 355425493 1047516763 1989101919 1015333397 2007634379 1174203514 1922088491 724686235
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1095927035030951211) 355425493 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (302672303375333541) 1047516763 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2051965496220922337) 1989101919 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3501338771664027637) 1015333397 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (764821625667301213) 2007634379 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1930276352421362751) 1174203514 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2558923567018966865) 1922088491 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2525804664995637679) 724686235 2147483647).mpr (by norm_num))
theorem SecondEncoder06N1_3Join : (word 856275055 1525648482 1761276977 557757323 1542924088 1189538512 802497546 1871129846) + (word 1383537673 0 0 0 0 0 0 0) * (word 355425493 1047516763 1989101919 1015333397 2007634379 1174203514 1922088491 724686235) = (word 243553809 987154574 362154680 1608789835 1129924884 343259921 25484554 1954923019) := by
  exact scalar_horner_cells 1383537673 856275055 1525648482 1761276977 557757323 1542924088 1189538512 802497546 1871129846 355425493 1047516763 1989101919 1015333397 2007634379 1174203514 1922088491 724686235 243553809 987154574 362154680 1608789835 1129924884 343259921 25484554 1954923019
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (491744560366372844) 243553809 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1449278906235160981) 987154574 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2751997442134371464) 362154680 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1404752005962322504) 1608789835 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2777637798499384155) 1129924884 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1624554798577521434) 343259921 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2659281838940718989) 25484554 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1002630709098161001) 1954923019 2147483647).mpr (by norm_num))
theorem SecondEncoder06N1_3 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) (word 1887284675 0 0 0 0 0 0 0) = (word 243553809 987154574 362154680 1608789835 1129924884 343259921 25484554 1954923019) := by
  rw [natural_eval_four (n := 4),SecondEncoder06Double2,SecondEncoder06Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+0) = 3+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder06N2_3]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+1) = 7+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder06N2_7]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+2) = 11+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder06N2_11]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+3) = 15+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder06N2_15]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1383537673 0 0 0 0 0 0 0)*b) SecondEncoder06N1_3Even SecondEncoder06N1_3Odd) SecondEncoder06N1_3Join
theorem SecondEncoder06N0_0Even : (word 1108638637 283315315 774219642 794139612 167473110 72816137 489850637 1002934345) + (word 1067566657 0 0 0 0 0 0 0) * (word 837879781 2143956593 1399968047 977511226 208289039 874791322 669144330 1562327090) = (word 1195072315 649871932 786471366 1429329726 2043250061 235837642 1351461095 1508413476) := by
  exact scalar_horner_cells 1067566657 1108638637 283315315 774219642 794139612 167473110 72816137 489850637 1002934345 837879781 2143956593 1399968047 977511226 208289039 874791322 669144330 1562327090 1195072315 649871932 786471366 1429329726 2043250061 235837642 1351461095 1508413476
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (894492517878700754) 1195072315 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2288816573025434916) 649871932 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1494559208616828521) 786471366 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1043558392514931094) 1429329726 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (222362433222445733) 2043250061 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (933898047272966691) 235837642 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (714356175918455447) 1351461095 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1667888309614772475) 1508413476 2147483647).mpr (by norm_num))
theorem SecondEncoder06N0_0Odd : (word 1101566204 1113804243 665071819 1871474212 1836527249 1371406786 984128748 1283727945) + (word 1067566657 0 0 0 0 0 0 0) * (word 243553809 987154574 362154680 1608789835 1129924884 343259921 25484554 1954923019) = (word 582749338 43524578 1064983282 669446912 414663996 1898869995 1516619961 1315373902) := by
  exact scalar_horner_cells 1067566657 1101566204 1113804243 665071819 1871474212 1836527249 1371406786 984128748 1283727945 243553809 987154574 362154680 1608789835 1129924884 343259921 25484554 1954923019 582749338 43524578 1064983282 669446912 414663996 1898869995 1516619961 1315373902
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (260009926775312717) 582749338 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1053853309621243361) 43524578 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (386624261709576579) 1064983282 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1717490387838005807) 669446912 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1206270132909520037) 414663996 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (366452847715460883) 1898869995 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (27206461103044726) 1516619961 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2087010633369905428) 1315373902 2147483647).mpr (by norm_num))
theorem SecondEncoder06N0_0Join : (word 1195072315 649871932 786471366 1429329726 2043250061 235837642 1351461095 1508413476) + (word 702107709 0 0 0 0 0 0 0) * (word 582749338 43524578 1064983282 669446912 414663996 1898869995 1516619961 1315373902) = (word 903852170 989730682 2035735498 188053152 1997041464 1843260913 216490113 507303059) := by
  exact scalar_horner_cells 702107709 1195072315 649871932 786471366 1429329726 2043250061 235837642 1351461095 1508413476 582749338 43524578 1064983282 669446912 414663996 1898869995 1516619961 1315373902 903852170 989730682 2035735498 188053152 1997041464 1843260913 216490113 507303059
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (409152803819518957) 903852170 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (30558942394643734) 989730682 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (747732973034792304) 2035735498 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (470023839110774334) 188053152 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (291138790279595225) 1997041464 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1333211262114129097) 1843260913 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1064830567592840444) 216490113 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (923534158320023994) 507303059 2147483647).mpr (by norm_num))
theorem SecondEncoder06N0_0 : naturalEval (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) (word 1067566657 0 0 0 0 0 0 0) = (word 903852170 989730682 2035735498 188053152 1997041464 1843260913 216490113 507303059) := by
  rw [natural_eval_four (n := 16),SecondEncoder06Double0,SecondEncoder06Twice0]
  have hl0 : laneCoefficients 16 0 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+0) = 0+4*j.val
    omega
  rw [hl0]
  rw [SecondEncoder06N1_0]
  have hl1 : laneCoefficients 16 1 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+1) = 1+4*j.val
    omega
  rw [hl1]
  rw [SecondEncoder06N1_1]
  have hl2 : laneCoefficients 16 2 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+2) = 2+4*j.val
    omega
  rw [hl2]
  rw [SecondEncoder06N1_2]
  have hl3 : laneCoefficients 16 3 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+3) = 3+4*j.val
    omega
  rw [hl3]
  rw [SecondEncoder06N1_3]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 702107709 0 0 0 0 0 0 0)*b) SecondEncoder06N0_0Even SecondEncoder06N0_0Odd) SecondEncoder06N0_0Join
theorem SecondEncoder06Actual : ConcreteProjection.secondEncoder FinalMessageValues
    (parentIndex (pinnedQueries ⟨6,by omega⟩)) = Second06Value := by
  unfold ConcreteProjection.secondEncoder
  change naturalEval FinalMessageValues (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine16X ⟨47690,by omega⟩)) = _
  rw [SecondEncoder06X]
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1067566657:ZMod AspisCircleGroupOrder.P) = (word 1067566657 0 0 0 0 0 0 0) from embedded_scalar_word 1067566657,Second06Value]
  simpa only [Nat.one_mul,Nat.zero_add] using SecondEncoder06N0_0
#print axioms SecondEncoder06X
#print axioms SecondEncoder06Actual
end AspisRefine.PinnedArithmetic
