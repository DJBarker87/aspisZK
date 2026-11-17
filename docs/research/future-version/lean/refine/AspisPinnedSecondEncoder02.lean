import AspisPinnedSecondEncoder01
import AspisPinnedNaturalEvalCells
import AspisPinnedScalarHornerCells
import R1NaturalEmbedding
import AspisPinnedFinalCoordinates
import AspisPinnedSecondValue02
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 AspisCircleTensorBinding AspisCircleGroupOrder
open AspisRefine.Pinned
attribute [local irreducible] naturalEval FinalMessageValues word
theorem CirclePower681844736 : (g^(681844736:Nat)).val = (1128482360,271812523) := by
  exact circle_power_even 340922368 1816126438 1656030334 1128482360 271812523 CirclePower340922368 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (555878771674416288) 1128482360 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6015120943414740584) 271812523 2147483647).mpr (by norm_num))
theorem SecondEncoder02X : AspisV5FriReleasedLineGeometry.storedLine16X ⟨4746,by omega⟩ = (1128482360:ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine16X AspisV5FriReleasedLineGeometry.storedLine16Point AspisV5FriReleasedLineGeometry.line16Point
  change AspisCircleGroupOrder.X (g^(681844736:Int)) = _
  exact circle_nat_coordinate 681844736 1128482360 271812523 CirclePower681844736
theorem SecondEncoder02Double0 : doubledFactor ((word 1128482360 0 0 0 0 0 0 0)) 1 = (word 265714236 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1128482360 : ZMod AspisCircleGroupOrder.P) 1 = 265714236 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2546944873662339199) 265714236 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1128482360:ZMod AspisCircleGroupOrder.P) = (word 1128482360 0 0 0 0 0 0 0) from embedded_scalar_word 1128482360,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (265714236:ZMod AspisCircleGroupOrder.P) = (word 265714236 0 0 0 0 0 0 0) from embedded_scalar_word 265714236] at hm
  exact hm
theorem SecondEncoder02Double1 : doubledFactor ((word 265714236 0 0 0 0 0 0 0)) 1 = (word 1095095341 0 0 0 0 0 0 0) := by
  have h : doubledFactor (265714236 : ZMod AspisCircleGroupOrder.P) 1 = 1095095341 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (141208110426127391) 1095095341 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (265714236:ZMod AspisCircleGroupOrder.P) = (word 265714236 0 0 0 0 0 0 0) from embedded_scalar_word 265714236,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1095095341:ZMod AspisCircleGroupOrder.P) = (word 1095095341 0 0 0 0 0 0 0) from embedded_scalar_word 1095095341] at hm
  exact hm
theorem SecondEncoder02Double2 : doubledFactor ((word 1095095341 0 0 0 0 0 0 0)) 1 = (word 382419709 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1095095341 : ZMod AspisCircleGroupOrder.P) 1 = 382419709 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2398467611759812561) 382419709 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1095095341:ZMod AspisCircleGroupOrder.P) = (word 1095095341 0 0 0 0 0 0 0) from embedded_scalar_word 1095095341,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (382419709:ZMod AspisCircleGroupOrder.P) = (word 382419709 0 0 0 0 0 0 0) from embedded_scalar_word 382419709] at hm
  exact hm
theorem SecondEncoder02Double3 : doubledFactor ((word 382419709 0 0 0 0 0 0 0)) 1 = (word 497622956 0 0 0 0 0 0 0) := by
  have h : doubledFactor (382419709 : ZMod AspisCircleGroupOrder.P) 1 = 497622956 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (292489667663289361) 497622956 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (382419709:ZMod AspisCircleGroupOrder.P) = (word 382419709 0 0 0 0 0 0 0) from embedded_scalar_word 382419709,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (497622956:ZMod AspisCircleGroupOrder.P) = (word 497622956 0 0 0 0 0 0 0) from embedded_scalar_word 497622956] at hm
  exact hm
theorem SecondEncoder02Double4 : doubledFactor ((word 497622956 0 0 0 0 0 0 0)) 1 = (word 667237054 0 0 0 0 0 0 0) := by
  have h : doubledFactor (497622956 : ZMod AspisCircleGroupOrder.P) 1 = 667237054 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (495257212676355871) 667237054 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (497622956:ZMod AspisCircleGroupOrder.P) = (word 497622956 0 0 0 0 0 0 0) from embedded_scalar_word 497622956,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (667237054:ZMod AspisCircleGroupOrder.P) = (word 667237054 0 0 0 0 0 0 0) from embedded_scalar_word 667237054] at hm
  exact hm
theorem SecondEncoder02Double5 : doubledFactor ((word 667237054 0 0 0 0 0 0 0)) 1 = (word 1283721580 0 0 0 0 0 0 0) := by
  have h : doubledFactor (667237054 : ZMod AspisCircleGroupOrder.P) 1 = 1283721580 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (890410572461197831) 1283721580 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (667237054:ZMod AspisCircleGroupOrder.P) = (word 667237054 0 0 0 0 0 0 0) from embedded_scalar_word 667237054,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1283721580:ZMod AspisCircleGroupOrder.P) = (word 1283721580 0 0 0 0 0 0 0) from embedded_scalar_word 1283721580] at hm
  exact hm
theorem SecondEncoder02Twice0 : doubledFactor (word 1128482360 0 0 0 0 0 0 0) 2 = (word 1095095341 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder02Double0,SecondEncoder02Double1]
theorem SecondEncoder02Twice2 : doubledFactor (word 1095095341 0 0 0 0 0 0 0) 2 = (word 497622956 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder02Double2,SecondEncoder02Double3]
theorem SecondEncoder02Twice4 : doubledFactor (word 497622956 0 0 0 0 0 0 0) 2 = (word 1283721580 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder02Double4,SecondEncoder02Double5]
theorem SecondEncoder02N2_0Even : (word 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200) + (word 497622956 0 0 0 0 0 0 0) * (word 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909) = (word 2089276288 324246159 351151875 1799873123 912662360 2036332675 698796513 822414830) := by
  exact scalar_horner_cells 497622956 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909 2089276288 324246159 351151875 1799873123 912662360 2036332675 698796513 822414830
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (374010368993153691) 2089276288 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (402114556583372913) 324246159 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (788665903742605335) 351151875 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (17820111012971468) 1799873123 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (677511360461413724) 912662360 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (529034664354051089) 2036332675 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (107479819916876090) 698796513 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (916171590408291204) 822414830 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_0Odd : (word 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927) + (word 497622956 0 0 0 0 0 0 0) * (word 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409) = (word 897075321 1731504591 969933963 822010465 577285619 249907436 543519267 2060174981) := by
  exact scalar_horner_cells 497622956 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409 897075321 1731504591 969933963 822010465 577285619 249907436 543519267 2060174981
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (648340771513666427) 897075321 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (465144465750465781) 1731504591 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (347761563587380722) 969933963 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (570582974151042559) 822010465 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (297237017499578103) 577285619 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (885648732598591299) 249907436 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (856945073476893729) 543519267 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (548518542988955931) 2060174981 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_0Join : (word 2089276288 324246159 351151875 1799873123 912662360 2036332675 698796513 822414830) + (word 667237054 0 0 0 0 0 0 0) * (word 897075321 1731504591 969933963 822010465 577285619 249907436 543519267 2060174981) = (word 821235981 1883150936 1548122686 312215584 1664102808 273571740 1691173281 750572315) := by
  exact scalar_horner_cells 667237054 2089276288 324246159 351151875 1799873123 912662360 2036332675 698796513 822414830 897075321 1731504591 969933963 822010465 577285619 249907436 543519267 2060174981 821235981 1883150936 1548122686 312215584 1664102808 273571740 1691173281 750572315
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (598561896489420622) 821235981 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1155324022610561073) 1883150936 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (647175880397816877) 1548122686 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (548475842823643233) 312215584 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (385186356650788786) 1664102808 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (166747503405666219) 273571740 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (362656195204115931) 1691173281 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1374625085869360804) 750572315 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_0 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) (word 497622956 0 0 0 0 0 0 0) = (word 821235981 1883150936 1548122686 312215584 1664102808 273571740 1691173281 750572315) := by
  rw [natural_eval_four (n := 1),SecondEncoder02Double4,SecondEncoder02Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 667237054 0 0 0 0 0 0 0)*b) SecondEncoder02N2_0Even SecondEncoder02N2_0Odd) SecondEncoder02N2_0Join
theorem SecondEncoder02N2_4Even : (word 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626) + (word 497622956 0 0 0 0 0 0 0) * (word 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860) = (word 1229524697 1823846156 1112656230 591218217 255362066 1186501153 1413279098 255829029) := by
  exact scalar_horner_cells 497622956 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860 1229524697 1823846156 1112656230 591218217 255362066 1186501153 1413279098 255829029
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (710222456607121338) 1229524697 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (820442547157472960) 1823846156 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1217516966322880) 1112656230 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (754899796682695534) 591218217 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (995519356103748841) 255362066 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (312720452513074929) 1186501153 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (463798792049487972) 1413279098 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (103549795550879786) 255829029 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_4Odd : (word 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811) + (word 497622956 0 0 0 0 0 0 0) * (word 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635) = (word 246336072 224219293 364129711 1175788954 1100477842 1546404571 1810944174 1173958753) := by
  exact scalar_horner_cells 497622956 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635 246336072 224219293 364129711 1175788954 1100477842 1546404571 1810944174 1173958753
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (626421830479760284) 246336072 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (965368247582062080) 224219293 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (920780497878361015) 364129711 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (664827512704023399) 1175788954 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (36486480554931469) 1100477842 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (892594419711475473) 1546404571 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (397716945352711622) 1810944174 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (249118828759291871) 1173958753 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_4Join : (word 1229524697 1823846156 1112656230 591218217 255362066 1186501153 1413279098 255829029) + (word 667237054 0 0 0 0 0 0 0) * (word 246336072 224219293 364129711 1175788954 1100477842 1546404571 1810944174 1173958753) = (word 1859084715 1949506530 130985592 1122405923 2002729274 585257334 967765086 176833666) := by
  exact scalar_horner_cells 667237054 1229524697 1823846156 1112656230 591218217 255362066 1186501153 1413279098 255829029 246336072 224219293 364129711 1175788954 1100477842 1546404571 1810944174 1173958753 1859084715 1949506530 130985592 1122405923 2002729274 585257334 967765086 176833666
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (164364556204736585) 1859084715 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (149607422335128978) 1949506530 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (242960836754167624) 130985592 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (784529958383919733) 1122405923 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (734279593543719534) 2002729274 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1031818431432674987) 585257334 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1208329057031502494) 967765086 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (783308780125062691) 176833666 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_4 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) (word 497622956 0 0 0 0 0 0 0) = (word 1859084715 1949506530 130985592 1122405923 2002729274 585257334 967765086 176833666) := by
  rw [natural_eval_four (n := 1),SecondEncoder02Double4,SecondEncoder02Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 667237054 0 0 0 0 0 0 0)*b) SecondEncoder02N2_4Even SecondEncoder02N2_4Odd) SecondEncoder02N2_4Join
theorem SecondEncoder02N2_8Even : (word 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522) + (word 497622956 0 0 0 0 0 0 0) * (word 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864) = (word 387067225 1687855992 2022894388 1562182322 635210069 3647835 775615608 989406794) := by
  exact scalar_horner_cells 497622956 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864 387067225 1687855992 2022894388 1562182322 635210069 3647835 775615608 989406794
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1011180288753094430) 387067225 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (590431981682515444) 1687855992 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (183493133810212644) 2022894388 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (173165386274871474) 1562182322 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (626184394339203726) 635210069 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (561870780353172572) 3647835 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (59450345353677036) 775615608 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (530801900614685506) 989406794 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_8Odd : (word 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772) + (word 497622956 0 0 0 0 0 0 0) * (word 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549) = (word 2055865643 1687904450 1177338783 831789043 326930437 1512964761 465013655 1353083415) := by
  exact scalar_horner_cells 497622956 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549 2055865643 1687904450 1177338783 831789043 326930437 1512964761 465013655 1353083415
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (373660363485020398) 2055865643 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1023516840576604793) 1687904450 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (583534577230446697) 1177338783 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (127503745700995069) 831789043 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (739733906126041058) 326930437 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (559742344247954741) 1512964761 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (54778895948468572) 465013655 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (146773170673911616) 1353083415 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_8Join : (word 387067225 1687855992 2022894388 1562182322 635210069 3647835 775615608 989406794) + (word 667237054 0 0 0 0 0 0 0) * (word 2055865643 1687904450 1177338783 831789043 326930437 1512964761 465013655 1353083415) = (word 2077728638 1717879870 172418539 953834246 1909950867 1169570278 1256482375 138875602) := by
  exact scalar_horner_cells 667237054 387067225 1687855992 2022894388 1562182322 635210069 3647835 775615608 989406794 2055865643 1687904450 1177338783 831789043 326930437 1512964761 465013655 1353083415 2077728638 1717879870 172418539 953834246 1909950867 1169570278 1256482375 138875602
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1371749735442202947) 2077728638 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1126232394339346292) 1717879870 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (785564063151759670) 172418539 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (555000472162981644) 953834246 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (218140102282022667) 1909950867 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1009506149939101929) 1169570278 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (310274342007587978) 1256482375 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (902827392630266204) 138875602 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_8 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) (word 497622956 0 0 0 0 0 0 0) = (word 2077728638 1717879870 172418539 953834246 1909950867 1169570278 1256482375 138875602) := by
  rw [natural_eval_four (n := 1),SecondEncoder02Double4,SecondEncoder02Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 667237054 0 0 0 0 0 0 0)*b) SecondEncoder02N2_8Even SecondEncoder02N2_8Odd) SecondEncoder02N2_8Join
theorem SecondEncoder02N2_12Even : (word 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325) + (word 497622956 0 0 0 0 0 0 0) * (word 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738) = (word 2132192301 412713453 570400614 2070110242 1264950353 553504548 496906279 1218421602) := by
  exact scalar_horner_cells 497622956 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738 2132192301 412713453 570400614 2070110242 1264950353 553504548 496906279 1218421602
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (383611798486577762) 2132192301 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (392675367463379352) 412713453 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (594330226025080580) 570400614 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (66189777397682594) 2070110242 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (815763710160224966) 1264950353 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (89335893646838297) 553504548 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (940144295779110820) 496906279 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (886162849742131853) 1218421602 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_12Odd : (word 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223) + (word 497622956 0 0 0 0 0 0 0) * (word 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288) = (word 105776690 1460939902 1331690643 339269595 1968826455 709947496 177546642 111966849) := by
  exact scalar_horner_cells 497622956 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288 105776690 1460939902 1331690643 339269595 1968826455 709947496 177546642 111966849
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (521620964758499120) 105776690 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (282108752004361130) 1460939902 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (210000288278108231) 1331690643 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (426784842292681408) 339269595 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (201304801211026699) 1968826455 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (808974452940133491) 709947496 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (687074757241417694) 177546642 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (962545262104227551) 111966849 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_12Join : (word 2132192301 412713453 570400614 2070110242 1264950353 553504548 496906279 1218421602) + (word 667237054 0 0 0 0 0 0 0) * (word 105776690 1460939902 1331690643 339269595 1968826455 709947496 177546642 111966849) = (word 1054217767 1437296130 624881565 1565175093 1932327400 1152756113 1836508764 1052483320) := by
  exact scalar_horner_cells 667237054 2132192301 412713453 570400614 2070110242 1264950353 553504548 496906279 1218421602 105776690 1460939902 1331690643 339269595 1968826455 709947496 177546642 111966849 1054217767 1437296130 624881565 1565175093 1932327400 1152756113 1836508764 1052483320
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (70578129149663561) 1054217767 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (974793236694242161) 1437296130 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (888553342045086336) 624881565 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (226373247149683372) 1565175093 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1313673964936413923) 1932327400 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (473703276279221332) 1152756113 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (118465698852578947) 1836508764 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (74708431690844448) 1052483320 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_12 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) (word 497622956 0 0 0 0 0 0 0) = (word 1054217767 1437296130 624881565 1565175093 1932327400 1152756113 1836508764 1052483320) := by
  rw [natural_eval_four (n := 1),SecondEncoder02Double4,SecondEncoder02Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 667237054 0 0 0 0 0 0 0)*b) SecondEncoder02N2_12Even SecondEncoder02N2_12Odd) SecondEncoder02N2_12Join
theorem SecondEncoder02N1_0Even : (word 821235981 1883150936 1548122686 312215584 1664102808 273571740 1691173281 750572315) + (word 1095095341 0 0 0 0 0 0 0) * (word 1859084715 1949506530 130985592 1122405923 2002729274 585257334 967765086 176833666) = (word 1591843630 1367146854 1718205514 392467363 500351759 438591115 353038873 103840961) := by
  exact scalar_horner_cells 1095095341 821235981 1883150936 1548122686 312215584 1664102808 273571740 1691173281 750572315 1859084715 1949506530 130985592 1122405923 2002729274 585257334 967765086 176833666 1591843630 1367146854 1718205514 392467363 500351759 438591115 353038873 103840961
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2035875010742048796) 1591843630 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2134895520135227666) 1367146854 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (143441713085449558) 1718205514 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1229141497300320327) 392467363 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2193179498905815242) 500351759 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (640912580023052634) 438591115 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1059795038552237607) 353038873 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (193649724519122421) 103840961 2147483647).mpr (by norm_num))
theorem SecondEncoder02N1_0Odd : (word 2077728638 1717879870 172418539 953834246 1909950867 1169570278 1256482375 138875602) + (word 1095095341 0 0 0 0 0 0 0) * (word 1054217767 1437296130 624881565 1565175093 1932327400 1152756113 1836508764 1052483320) = (word 1365233450 305733837 974409692 1246134834 1844921197 1915738193 707603706 1606214724) := by
  exact scalar_horner_cells 1095095341 2077728638 1717879870 172418539 953834246 1909950867 1169570278 1256482375 138875602 1054217767 1437296130 624881565 1565175093 1932327400 1152756113 1836508764 1052483320 1365233450 305733837 974409692 1246134834 1844921197 1915738193 707603706 1606214724
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1154468967118852185) 1365233450 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1573976297318210200) 305733837 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (684304890680707204) 974409692 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1714015953147375959) 1246134834 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2116082734936594267) 1844921197 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1262377849825139811) 1915738193 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2011152192418550899) 707603706 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1152569580351087722) 1606214724 2147483647).mpr (by norm_num))
theorem SecondEncoder02N1_0Join : (word 1591843630 1367146854 1718205514 392467363 500351759 438591115 353038873 103840961) + (word 382419709 0 0 0 0 0 0 0) * (word 1365233450 305733837 974409692 1246134834 1844921197 1915738193 707603706 1606214724) = (word 1858460628 842336198 1323243788 1132737567 1939250960 1539478889 386504350 1102060253) := by
  exact scalar_horner_cells 382419709 1591843630 1367146854 1718205514 392467363 500351759 438591115 353038873 103840961 1365233450 305733837 974409692 1246134834 1844921197 1915738193 707603706 1606214724 1858460628 842336198 1323243788 1132737567 1939250960 1539478889 386504350 1102060253
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (522092180257909680) 1858460628 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (116918646344140287) 842336198 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (372633472579625142) 1323243788 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (476546520985510669) 1132737567 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (705534227785023432) 1939250960 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (732616042725836952) 1539478889 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (270601603688880427) 386504350 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (614248167447436277) 1102060253 2147483647).mpr (by norm_num))
theorem SecondEncoder02N1_0 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) (word 1095095341 0 0 0 0 0 0 0) = (word 1858460628 842336198 1323243788 1132737567 1939250960 1539478889 386504350 1102060253) := by
  rw [natural_eval_four (n := 4),SecondEncoder02Double2,SecondEncoder02Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+0) = 0+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder02N2_0]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+1) = 4+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder02N2_4]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+2) = 8+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder02N2_8]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+3) = 12+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder02N2_12]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 382419709 0 0 0 0 0 0 0)*b) SecondEncoder02N1_0Even SecondEncoder02N1_0Odd) SecondEncoder02N1_0Join
theorem SecondEncoder02N2_1Even : (word 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410) + (word 497622956 0 0 0 0 0 0 0) * (word 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958) = (word 1845302230 618889767 1075888328 1431406852 1341705222 300147426 223496992 1175022712) := by
  exact scalar_horner_cells 497622956 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958 1845302230 618889767 1075888328 1431406852 1341705222 300147426 223496992 1175022712
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (617194960283477183) 1845302230 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (334919009731855366) 618889767 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (570202695853226015) 1075888328 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (518279234568777877) 1431406852 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (372500195467986462) 1341705222 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (635496402788575657) 300147426 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (407046029339659958) 223496992 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (170896144212894258) 1175022712 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_1Odd : (word 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642) + (word 497622956 0 0 0 0 0 0 0) * (word 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752) = (word 413002923 1071938778 23890698 2033952226 816299827 1356922892 649249485 416114026) := by
  exact scalar_horner_cells 497622956 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752 413002923 1071938778 23890698 2033952226 816299827 1356922892 649249485 416114026
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (292067255397820781) 413002923 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (685573117310743198) 1071938778 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (161797937749222990) 23890698 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (977641472769201768) 2033952226 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (747084242775401697) 816299827 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (676824121041477669) 1356922892 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (467111634850790320) 649249485 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (859042902879602554) 416114026 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_1Join : (word 1845302230 618889767 1075888328 1431406852 1341705222 300147426 223496992 1175022712) + (word 667237054 0 0 0 0 0 0 0) * (word 413002923 1071938778 23890698 2033952226 816299827 1356922892 649249485 416114026) = (word 789480759 844996856 1800632902 230741180 1680299682 155308342 1961388418 1874559370) := by
  exact scalar_horner_cells 667237054 1845302230 618889767 1075888328 1431406852 1341705222 300147426 223496992 1175022712 413002923 1071938778 23890698 2033952226 816299827 1356922892 649249485 416114026 789480759 844996856 1800632902 230741180 1680299682 155308342 1961388418 1874559370
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (275570855481211072) 789480759 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (715237272919969779) 844996856 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (15940760027412020) 1800632902 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1357128292684389056) 230741180 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (544665493089894880) 1680299682 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (905389233263387594) 155308342 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (433203313905914182) 1961388418 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (277646698011342116) 1874559370 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_1 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) (word 497622956 0 0 0 0 0 0 0) = (word 789480759 844996856 1800632902 230741180 1680299682 155308342 1961388418 1874559370) := by
  rw [natural_eval_four (n := 1),SecondEncoder02Double4,SecondEncoder02Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 667237054 0 0 0 0 0 0 0)*b) SecondEncoder02N2_1Even SecondEncoder02N2_1Odd) SecondEncoder02N2_1Join
theorem SecondEncoder02N2_5Even : (word 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055) + (word 497622956 0 0 0 0 0 0 0) * (word 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331) = (word 1315993284 154139557 1368068994 988264757 196493352 1549621411 2030213189 1459265370) := by
  exact scalar_horner_cells 497622956 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331 1315993284 154139557 1368068994 988264757 196493352 1549621411 2030213189 1459265370
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (679656001243396020) 1315993284 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (252395724576037503) 154139557 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (365519671050757914) 1368068994 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (628422467789423462) 988264757 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (563081984945246206) 196493352 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (33501090040204931) 1549621411 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (772669901030584809) 2030213189 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (865107223795706491) 1459265370 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_5Odd : (word 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285) + (word 497622956 0 0 0 0 0 0 0) * (word 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097) = (word 1060058119 1040238015 2053094395 707115409 1544284101 1739821350 1465585567 750292143) := by
  exact scalar_horner_cells 497622956 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097 1060058119 1040238015 2053094395 707115409 1544284101 1739821350 1465585567 750292143
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (786713723704787994) 1060058119 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (421561585091044785) 1040238015 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (464527573477167424) 2053094395 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (829000607676453439) 707115409 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (95632570093692196) 1544284101 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (246291104463163454) 1739821350 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (529307288979774278) 1465585567 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1062985383605147017) 750292143 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_5Join : (word 1315993284 154139557 1368068994 988264757 196493352 1549621411 2030213189 1459265370) + (word 667237054 0 0 0 0 0 0 0) * (word 1060058119 1040238015 2053094395 707115409 1544284101 1739821350 1465585567 750292143) = (word 323446646 315542348 1616654483 2141174980 155278221 519843590 1235324743 1365430952) := by
  exact scalar_horner_cells 667237054 1315993284 154139557 1368068994 988264757 196493352 1549621411 2030213189 1459265370 1060058119 1040238015 2053094395 707115409 1544284101 1739821350 1465585567 750292143 323446646 315542348 1616654483 2141174980 155278221 519843590 1235324743 1365430952
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (707310057706334710) 323446646 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (694085348741547367) 315542348 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1369900657071781324) 1616654483 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (471813603327429843) 2141174980 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1030403574286771806) 155278221 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1160873273609924311) 519843590 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (977892998140212807) 1235324743 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (500622720593932092) 1365430952 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_5 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) (word 497622956 0 0 0 0 0 0 0) = (word 323446646 315542348 1616654483 2141174980 155278221 519843590 1235324743 1365430952) := by
  rw [natural_eval_four (n := 1),SecondEncoder02Double4,SecondEncoder02Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 667237054 0 0 0 0 0 0 0)*b) SecondEncoder02N2_5Even SecondEncoder02N2_5Odd) SecondEncoder02N2_5Join
theorem SecondEncoder02N2_9Even : (word 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041) + (word 497622956 0 0 0 0 0 0 0) * (word 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747) = (word 2079886951 120623930 1136219011 1049589124 35618543 568014436 784332783 2041172530) := by
  exact scalar_horner_cells 497622956 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747 2079886951 120623930 1136219011 1049589124 35618543 568014436 784332783 2041172530
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (457486292453026736) 2079886951 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (248622670936670521) 120623930 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (963598384814001219) 1136219011 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (336361047578998870) 1049589124 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (537805189578631422) 35618543 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (285406076959934403) 568014436 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (648758785535263380) 784332783 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (782150201676943173) 2041172530 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_9Odd : (word 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742) + (word 497622956 0 0 0 0 0 0 0) * (word 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285) = (word 1172443214 163095009 1040120998 1867184277 373204016 1620817688 1122095019 1623296950) := by
  exact scalar_horner_cells 497622956 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285 1172443214 163095009 1040120998 1867184277 373204016 1620817688 1122095019 1623296950
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (931815888867630356) 1172443214 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (848812202485446010) 163095009 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (165326488473191813) 1040120998 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (129732611423677015) 1867184277 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (985249370014615046) 373204016 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (640054296416082717) 1620817688 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1015059607027278080) 1122095019 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (889577312638515202) 1623296950 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_9Join : (word 2079886951 120623930 1136219011 1049589124 35618543 568014436 784332783 2041172530) + (word 667237054 0 0 0 0 0 0 0) * (word 1172443214 163095009 1040120998 1867184277 373204016 1620817688 1122095019 1623296950) = (word 355394371 1863314985 1429711510 1958939213 1705613107 1214568443 1807987290 2115292704) := by
  exact scalar_horner_cells 667237054 2079886951 120623930 1136219011 1049589124 35618543 568014436 784332783 2041172530 1172443214 163095009 1040120998 1867184277 373204016 1620817688 1122095019 1623296950 355394371 1863314985 1429711510 1958939213 1705613107 1214568443 1807987290 2115292704
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (782297558171538507) 355394371 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (108823033447887416) 1863314985 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (694007271645278903) 1429711510 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1245854537310189082) 1958939213 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (249015548212427407) 1705613107 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1081469619780225588) 1214568443 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (748703375569966809) 1807987290 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1083123876726357830) 2115292704 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_9 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) (word 497622956 0 0 0 0 0 0 0) = (word 355394371 1863314985 1429711510 1958939213 1705613107 1214568443 1807987290 2115292704) := by
  rw [natural_eval_four (n := 1),SecondEncoder02Double4,SecondEncoder02Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 667237054 0 0 0 0 0 0 0)*b) SecondEncoder02N2_9Even SecondEncoder02N2_9Odd) SecondEncoder02N2_9Join
theorem SecondEncoder02N2_13Even : (word 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509) + (word 497622956 0 0 0 0 0 0 0) * (word 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963) = (word 2060268793 2127179931 1883549317 1642424298 736768506 890207737 530688393 1127625361) := by
  exact scalar_horner_cells 497622956 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963 2060268793 2127179931 1883549317 1642424298 736768506 890207737 530688393 1127625361
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (974437321967495632) 2060268793 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (912864838411347236) 2127179931 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (828828307649953949) 1883549317 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (942843026738911857) 1642424298 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (943647952096275546) 736768506 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (329690522977887848) 890207737 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (161437794511000550) 530688393 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (808535771840853137) 1127625361 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_13Odd : (word 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964) + (word 497622956 0 0 0 0 0 0 0) * (word 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140) = (word 119707509 192863930 877606415 751471245 1582382719 1895673023 671422223 2082486850) := by
  exact scalar_horner_cells 497622956 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140 119707509 192863930 877606415 751471245 1582382719 1895673023 671422223 2082486850
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (189069577855118310) 119707509 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (281388675847125941) 192863930 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (590419615661426441) 877606415 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (554289691380683642) 751471245 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1018868386631368627) 1582382719 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (589929487896803651) 1895673023 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (118850221814356932) 671422223 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (561628784647314804) 2082486850 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_13Join : (word 2060268793 2127179931 1883549317 1642424298 736768506 890207737 530688393 1127625361) + (word 667237054 0 0 0 0 0 0 0) * (word 119707509 192863930 877606415 751471245 1582382719 1895673023 671422223 2082486850) = (word 2131404920 69075214 672788491 721938703 577269658 898588324 245130213 967800798) := by
  exact scalar_horner_cells 667237054 2060268793 2127179931 1883549317 1642424298 736768506 890207737 530688393 1127625361 119707509 192863930 877606415 751471245 1582382719 1895673023 671422223 2082486850 2131404920 69075214 672788491 721938703 577269658 898588324 245130213 967800798
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (79873287707107279) 2131404920 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (128685962603242151) 69075214 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (585571520799650727) 672788491 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (501409461321936528) 721938703 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1055824384462838332) 577269658 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1264863284104001979) 898588324 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (447997786595339435) 245130213 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1389512391915365261) 967800798 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_13 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) (word 497622956 0 0 0 0 0 0 0) = (word 2131404920 69075214 672788491 721938703 577269658 898588324 245130213 967800798) := by
  rw [natural_eval_four (n := 1),SecondEncoder02Double4,SecondEncoder02Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 667237054 0 0 0 0 0 0 0)*b) SecondEncoder02N2_13Even SecondEncoder02N2_13Odd) SecondEncoder02N2_13Join
theorem SecondEncoder02N1_1Even : (word 789480759 844996856 1800632902 230741180 1680299682 155308342 1961388418 1874559370) + (word 1095095341 0 0 0 0 0 0 0) * (word 323446646 315542348 1616654483 2141174980 155278221 519843590 1235324743 1365430952) = (word 384578546 1646629687 1334059573 722473141 590245756 351405171 2074385124 760626746) := by
  exact scalar_horner_cells 1095095341 789480759 844996856 1800632902 230741180 1680299682 155308342 1961388418 1874559370 323446646 315542348 1616654483 2141174980 155278221 519843590 1235324743 1365430952 384578546 1646629687 1334059573 722473141 590245756 351405171 2074385124 760626746
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (354204915886157045) 384578546 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (345548956027997524) 1646629687 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1770390794140696605) 1334059573 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2344790745094509360) 722473141 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (170044458056168043) 590245756 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (569278293613022532) 351405171 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1352798372642710781) 2074385124 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1495277075866954002) 760626746 2147483647).mpr (by norm_num))
theorem SecondEncoder02N1_1Odd : (word 355394371 1863314985 1429711510 1958939213 1705613107 1214568443 1807987290 2115292704) + (word 1095095341 0 0 0 0 0 0 0) * (word 2131404920 69075214 672788491 721938703 577269658 898588324 245130213 967800798) = (word 1588762685 1511338280 1861879007 1210313698 780045127 779899120 422004956 997280571) := by
  exact scalar_horner_cells 1095095341 355394371 1863314985 1429711510 1958939213 1705613107 1214568443 1807987290 2115292704 2131404920 69075214 672788491 721938703 577269658 898588324 245130213 967800798 1588762685 1511338280 1861879007 1210313698 780045127 779899120 422004956 997280571
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2334091598031872091) 1588762685 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (75643946893292959) 1511338280 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (736767543402231941) 1861879007 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (790591712101821936) 1210313698 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (632165314682076485) 780045127 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (984039888303966927) 779899120 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (268440956002624923) 422004956 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1059834147021174822) 997280571 2147483647).mpr (by norm_num))
theorem SecondEncoder02N1_1Join : (word 384578546 1646629687 1334059573 722473141 590245756 351405171 2074385124 760626746) + (word 382419709 0 0 0 0 0 0 0) * (word 1588762685 1511338280 1861879007 1210313698 780045127 779899120 422004956 997280571) = (word 1072198962 1518741747 208970759 1047473747 1236989853 1766002952 724502094 1712433984) := by
  exact scalar_horner_cells 382419709 384578546 1646629687 1334059573 722473141 590245756 351405171 2074385124 760626746 1588762685 1511338280 1861879007 1210313698 780045127 779899120 422004956 997280571 1072198962 1518741747 208970759 1047473747 1236989853 1766002952 724502094 1712433984
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (607574164052337211) 1072198962 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (577965546884790207) 1518741747 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (712019229384208536) 208970759 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (462847812910347023) 1047473747 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (298304631064453799) 1236989853 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (298248794871161251) 1766002952 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (161383014544462928) 724502094 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (381379746513800585) 1712433984 2147483647).mpr (by norm_num))
theorem SecondEncoder02N1_1 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) (word 1095095341 0 0 0 0 0 0 0) = (word 1072198962 1518741747 208970759 1047473747 1236989853 1766002952 724502094 1712433984) := by
  rw [natural_eval_four (n := 4),SecondEncoder02Double2,SecondEncoder02Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+0) = 1+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder02N2_1]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+1) = 5+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder02N2_5]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+2) = 9+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder02N2_9]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+3) = 13+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder02N2_13]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 382419709 0 0 0 0 0 0 0)*b) SecondEncoder02N1_1Even SecondEncoder02N1_1Odd) SecondEncoder02N1_1Join
theorem SecondEncoder02N2_2Even : (word 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473) + (word 497622956 0 0 0 0 0 0 0) * (word 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432) = (word 211155438 481210988 1220713947 931082865 65038388 2120605807 493384106 1703404055) := by
  exact scalar_horner_cells 497622956 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432 211155438 481210988 1220713947 931082865 65038388 2120605807 493384106 1703404055
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (602956036115642186) 211155438 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (998778149879018381) 481210988 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (990653066783201901) 1220713947 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (882867321050106916) 931082865 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (87547034985453843) 65038388 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (640670167308543025) 2120605807 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (319290319408185333) 493384106 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (528317550511912465) 1703404055 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_2Odd : (word 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874) + (word 497622956 0 0 0 0 0 0 0) * (word 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147) = (word 590687263 42257089 903912856 368340326 1568662925 129254854 705131566 1114722470) := by
  exact scalar_horner_cells 497622956 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147 590687263 42257089 903912856 368340326 1568662925 129254854 705131566 1114722470
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (860704404709408750) 590687263 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (983295346395975408) 42257089 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (232417102989701465) 903912856 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (925818994882123381) 368340326 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (354659661764879203) 1568662925 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (451604904023911741) 129254854 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (319485293955211217) 705131566 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (641391278426420406) 1114722470 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_2Join : (word 211155438 481210988 1220713947 931082865 65038388 2120605807 493384106 1703404055) + (word 667237054 0 0 0 0 0 0 0) * (word 590687263 42257089 903912856 368340326 1568662925 129254854 705131566 1114722470) = (word 1909928543 2138717944 669088028 604097982 542950027 1807962530 1975001078 1347043522) := by
  exact scalar_horner_cells 667237054 211155438 481210988 1220713947 931082865 65038388 2120605807 493384106 1703404055 590687263 42257089 903912856 368340326 1568662925 129254854 705131566 1114722470 1909928543 2138717944 669088028 604097982 542950027 1807962530 1975001078 1347043522
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (394128429410598640) 1909928543 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (28195496056186794) 2138717944 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (603124152330880171) 669088028 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (245770314920722469) 604097982 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1046670028861061338) 542950027 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (86243630118765923) 1807962530 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (470489909273630670) 1975001078 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (743784138613807435) 1347043522 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_2 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) (word 497622956 0 0 0 0 0 0 0) = (word 1909928543 2138717944 669088028 604097982 542950027 1807962530 1975001078 1347043522) := by
  rw [natural_eval_four (n := 1),SecondEncoder02Double4,SecondEncoder02Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 667237054 0 0 0 0 0 0 0)*b) SecondEncoder02N2_2Even SecondEncoder02N2_2Odd) SecondEncoder02N2_2Join
theorem SecondEncoder02N2_6Even : (word 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071) + (word 497622956 0 0 0 0 0 0 0) * (word 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243) = (word 966177392 1619878832 405879293 1185774706 1822457223 1468087203 166279406 1690764093) := by
  exact scalar_horner_cells 497622956 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243 966177392 1619878832 405879293 1185774706 1822457223 1468087203 166279406 1690764093
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (696868563360622056) 966177392 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (210337752736520588) 1619878832 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (869932813918141291) 405879293 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (51382017773823258) 1185774706 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (53276912883461988) 1822457223 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (587002018434274608) 1468087203 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (549008214611216590) 166279406 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (400308429713483379) 1690764093 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_6Odd : (word 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363) + (word 497622956 0 0 0 0 0 0 0) * (word 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641) = (word 827052155 267360580 1263178439 473055563 337274163 198174341 1181278858 1139806585) := by
  exact scalar_horner_cells 497622956 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641 827052155 267360580 1263178439 473055563 337274163 198174341 1181278858 1139806585
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1008490276014919515) 827052155 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (671654115348788620) 267360580 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (321627338584180239) 1263178439 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (95287330961437350) 473055563 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (670456438018966539) 337274163 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (994184027092536399) 198174341 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1057463116952971350) 1181278858 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (766692984999142159) 1139806585 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_6Join : (word 966177392 1619878832 405879293 1185774706 1822457223 1468087203 166279406 1690764093) + (word 667237054 0 0 0 0 0 0 0) * (word 827052155 267360580 1263178439 473055563 337274163 198174341 1181278858 1139806585) = (word 940530318 1331829485 978516923 1262400074 2124622864 1628241914 2133266972 723663111) := by
  exact scalar_horner_cells 667237054 966177392 1619878832 405879293 1185774706 1822457223 1468087203 166279406 1690764093 827052155 267360580 1263178439 473055563 337274163 198174341 1181278858 1139806585 940530318 1331829485 978516923 1262400074 2124622864 1628241914 2133266972 723663111
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (551839844372728762) 940530318 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (178392887374810152) 1331829485 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (842839460720557999) 978516923 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (315640201420206108) 1262400074 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (225041820732893025) 2124622864 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (132229264935318617) 1628241914 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (788193025330683738) 2133266972 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (760521189595964683) 723663111 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_6 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) (word 497622956 0 0 0 0 0 0 0) = (word 940530318 1331829485 978516923 1262400074 2124622864 1628241914 2133266972 723663111) := by
  rw [natural_eval_four (n := 1),SecondEncoder02Double4,SecondEncoder02Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 667237054 0 0 0 0 0 0 0)*b) SecondEncoder02N2_6Even SecondEncoder02N2_6Odd) SecondEncoder02N2_6Join
theorem SecondEncoder02N2_10Even : (word 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547) + (word 497622956 0 0 0 0 0 0 0) * (word 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058) = (word 311912485 1684957012 1893619762 1778905505 323563820 722173931 1406516339 852388841) := by
  exact scalar_horner_cells 497622956 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058 311912485 1684957012 1893619762 1778905505 323563820 722173931 1406516339 852388841
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (536213951717138598) 311912485 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (928282825661779637) 1684957012 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (805000129760622974) 1893619762 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (94235176949406936) 1778905505 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (685583576955212777) 323563820 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (666172208528101307) 722173931 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (113158873341342121) 1406516339 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (718512342255342995) 852388841 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_10Odd : (word 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010) + (word 497622956 0 0 0 0 0 0 0) * (word 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762) = (word 933807797 1029465924 1329495225 644051528 277348545 90722303 760493296 514671190) := by
  exact scalar_horner_cells 497622956 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762 933807797 1029465924 1329495225 644051528 277348545 90722303 760493296 514671190
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (458947136385172155) 933807797 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (659346341869090626) 1029465924 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (621956444261660811) 1329495225 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (450009317746536474) 644051528 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1051908028973301554) 277348545 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (646939984304244485) 90722303 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (49770801170387041) 760493296 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1009673874199484482) 514671190 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_10Join : (word 311912485 1684957012 1893619762 1778905505 323563820 722173931 1406516339 852388841) + (word 667237054 0 0 0 0 0 0 0) * (word 933807797 1029465924 1329495225 644051528 277348545 90722303 760493296 514671190) = (word 745804883 1154295715 729610251 1695581839 688743308 981451411 1729685275 1747137199) := by
  exact scalar_horner_cells 667237054 311912485 1684957012 1893619762 1778905505 323563820 722173931 1406516339 852388841 933807797 1029465924 1329495225 644051528 277348545 90722303 760493296 514671190 745804883 1154295715 729610251 1695581839 688743308 981451411 1729685275 1747137199
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (623071163784422523) 745804883 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (686897812008104908) 1154295715 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (887088479129686912) 729610251 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (429735045945824017) 1695581839 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (185057226420550250) 688743308 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (60533282907989293) 981451411 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (507429307816306323) 1729685275 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (343407689446663101) 1747137199 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_10 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) (word 497622956 0 0 0 0 0 0 0) = (word 745804883 1154295715 729610251 1695581839 688743308 981451411 1729685275 1747137199) := by
  rw [natural_eval_four (n := 1),SecondEncoder02Double4,SecondEncoder02Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 667237054 0 0 0 0 0 0 0)*b) SecondEncoder02N2_10Even SecondEncoder02N2_10Odd) SecondEncoder02N2_10Join
theorem SecondEncoder02N2_14Even : (word 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597) + (word 497622956 0 0 0 0 0 0 0) * (word 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208) = (word 764228670 1020384111 920466431 839926907 124555671 1453941356 1795793302 153725970) := by
  exact scalar_horner_cells 497622956 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208 764228670 1020384111 920466431 839926907 124555671 1453941356 1795793302 153725970
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (499865210168636089) 764228670 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (508867816207817285) 1020384111 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (779094084365936669) 920466431 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (712914230332273933) 839926907 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (725138853291894195) 124555671 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (78885712987479590) 1453941356 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (802786598008749382) 1795793302 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (486061287754432445) 153725970 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_14Odd : (word 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824) + (word 497622956 0 0 0 0 0 0 0) * (word 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825) = (word 1656293822 107172993 1130103595 1256167988 1819721003 1709880753 1738804850 553518949) := by
  exact scalar_horner_cells 497622956 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825 1656293822 107172993 1130103595 1256167988 1819721003 1709880753 1738804850 553518949
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (425440609040996809) 1656293822 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (468295550633239516) 107172993 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (509088781647394834) 1130103595 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (697860454134907247) 1256167988 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (527570166189531297) 1819721003 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (478024567984890898) 1709880753 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (766630770849403187) 1738804850 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (921137824314225524) 553518949 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_14Join : (word 764228670 1020384111 920466431 839926907 124555671 1453941356 1795793302 153725970) + (word 667237054 0 0 0 0 0 0 0) * (word 1656293822 107172993 1130103595 1256167988 1819721003 1709880753 1738804850 553518949) = (word 1861876305 737206459 535043943 440139407 791872426 266724136 503307432 827934564) := by
  exact scalar_horner_cells 667237054 764228670 1020384111 920466431 839926907 124555671 1453941356 1795793302 153725970 1656293822 107172993 1130103595 1256167988 1819721003 1709880753 1738804850 553518949 1861876305 737206459 535043943 440139407 791872426 266724136 503307432 827934564
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1105140611113909058) 1861876305 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (71509793138066733) 737206459 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (754046994363075561) 535043943 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (838161828482154259) 440139407 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1214185281268200833) 791872426 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1140895797776963018) 266724136 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1160195027390705202) 503307432 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (369328353017662216) 827934564 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_14 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) (word 497622956 0 0 0 0 0 0 0) = (word 1861876305 737206459 535043943 440139407 791872426 266724136 503307432 827934564) := by
  rw [natural_eval_four (n := 1),SecondEncoder02Double4,SecondEncoder02Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 667237054 0 0 0 0 0 0 0)*b) SecondEncoder02N2_14Even SecondEncoder02N2_14Odd) SecondEncoder02N2_14Join
theorem SecondEncoder02N1_2Even : (word 1909928543 2138717944 669088028 604097982 542950027 1807962530 1975001078 1347043522) + (word 1095095341 0 0 0 0 0 0 0) * (word 940530318 1331829485 978516923 1262400074 2124622864 1628241914 2133266972 723663111) = (word 375658118 1231118023 320047674 1207783376 879539100 1759962227 1761129450 2020211685) := by
  exact scalar_horner_cells 1095095341 1909928543 2138717944 669088028 604097982 542950027 1807962530 1975001078 1347043522 940530318 1331829485 978516923 1262400074 2124622864 1628241914 2133266972 723663111 375658118 1231118023 320047674 1207783376 879539100 1759962227 1761129450 2020211685
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1029970371220976981) 375658118 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1458480266168647329) 1231118023 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1071569324136043771) 320047674 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1382448440119553216) 1207783376 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2326664600291426651) 879539100 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1783080135850285204) 1759962227 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2336130724121378530) 1761129450 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (792480102656709373) 2020211685 2147483647).mpr (by norm_num))
theorem SecondEncoder02N1_2Odd : (word 745804883 1154295715 729610251 1695581839 688743308 981451411 1729685275 1747137199) + (word 1095095341 0 0 0 0 0 0 0) * (word 1861876305 737206459 535043943 440139407 791872426 266724136 503307432 827934564) = (word 1931256931 470732625 1587414766 693532875 1928427527 1340684860 1080171608 1058132338) := by
  exact scalar_horner_cells 1095095341 745804883 1154295715 729610251 1695581839 688743308 981451411 1729685275 1747137199 1861876305 737206459 535043943 440139407 791872426 266724136 503307432 827934564 1931256931 470732625 1587414766 693532875 1928427527 1340684860 1080171608 1058132338
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2038932067869599888) 1931256931 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (807311359760303234) 470732625 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (585924129939179814) 1587414766 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (481994615691784626) 693532875 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (867175805067710574) 1928427527 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (292088359647301787) 1340684860 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (551169625603559587) 1080171608 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (906667285436403523) 1058132338 2147483647).mpr (by norm_num))
theorem SecondEncoder02N1_2Join : (word 375658118 1231118023 320047674 1207783376 879539100 1759962227 1761129450 2020211685) + (word 382419709 0 0 0 0 0 0 0) * (word 1931256931 470732625 1587414766 693532875 1928427527 1340684860 1080171608 1058132338) = (word 756337225 900808098 1453140164 804030456 1778853956 1731716470 1786544396 1369871571) := by
  exact scalar_horner_cells 382419709 375658118 1231118023 320047674 1207783376 879539100 1759962227 1761129450 2020211685 1931256931 470732625 1587414766 693532875 1928427527 1340684860 1080171608 1058132338 756337225 900808098 1453140164 804030456 1778853956 1731716470 1786544396 1369871571
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (738550713932911197) 756337225 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (180017434700424148) 900808098 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (607058693196070768) 1453140164 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (265220641447216751) 804030456 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (737468694582468743) 1778853956 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (512704315781867967) 1731716470 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (413078913762551522) 1786544396 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (404650662801661327) 1369871571 2147483647).mpr (by norm_num))
theorem SecondEncoder02N1_2 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) (word 1095095341 0 0 0 0 0 0 0) = (word 756337225 900808098 1453140164 804030456 1778853956 1731716470 1786544396 1369871571) := by
  rw [natural_eval_four (n := 4),SecondEncoder02Double2,SecondEncoder02Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+0) = 2+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder02N2_2]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+1) = 6+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder02N2_6]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+2) = 10+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder02N2_10]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+3) = 14+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder02N2_14]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 382419709 0 0 0 0 0 0 0)*b) SecondEncoder02N1_2Even SecondEncoder02N1_2Odd) SecondEncoder02N1_2Join
theorem SecondEncoder02N2_3Even : (word 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197) + (word 497622956 0 0 0 0 0 0 0) * (word 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545) = (word 663255923 848033302 2095809329 1088742162 1525868660 509647594 2032711072 21338725) := by
  exact scalar_horner_cells 497622956 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545 663255923 848033302 2095809329 1088742162 1525868660 509647594 2032711072 21338725
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (376216960701517001) 663255923 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (939916984986202893) 848033302 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (981598754764019062) 2095809329 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1030366584814416172) 1088742162 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (331455637059782186) 1525868660 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (713363296749869731) 509647594 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (533878449007707747) 2032711072 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (481578868627982217) 21338725 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_3Odd : (word 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592) + (word 497622956 0 0 0 0 0 0 0) * (word 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735) = (word 1892076465 2102713776 972629982 2040956021 1760415529 1609494714 1689486154 691972867) := by
  exact scalar_horner_cells 497622956 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735 1892076465 2102713776 972629982 2040956021 1760415529 1609494714 1689486154 691972867
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (613783688999442859) 1892076465 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (383329088677422628) 2102713776 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (147486149896647712) 972629982 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (65045162142226432) 2040956021 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (809186030521954905) 1760415529 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (89234831974916996) 1609494714 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (500970312621090714) 1689486154 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (904705773507074252) 691972867 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_3Join : (word 663255923 848033302 2095809329 1088742162 1525868660 509647594 2032711072 21338725) + (word 667237054 0 0 0 0 0 0 0) * (word 1892076465 2102713776 972629982 2040956021 1760415529 1609494714 1689486154 691972867) = (word 1048124056 19093604 146318382 726852192 1720260137 657590292 1331611404 1806096922) := by
  exact scalar_horner_cells 667237054 663255923 848033302 2095809329 1088742162 1525868660 509647594 2032711072 21338725 1892076465 2102713776 972629982 2040956021 1760415529 1609494714 1689486154 691972867 1048124056 19093604 146318382 726852192 1720260137 657590292 1331611404 1806096922
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1262463527112590033) 1048124056 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1403008546151489206) 19093604 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (648974765917562357) 146318382 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1361801483884344296) 726852192 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1174614472911680226) 1720260137 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1073914511907580150) 657590292 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1127287766201461388) 1331611404 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (461709937246352543) 1806096922 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_3 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) (word 497622956 0 0 0 0 0 0 0) = (word 1048124056 19093604 146318382 726852192 1720260137 657590292 1331611404 1806096922) := by
  rw [natural_eval_four (n := 1),SecondEncoder02Double4,SecondEncoder02Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 667237054 0 0 0 0 0 0 0)*b) SecondEncoder02N2_3Even SecondEncoder02N2_3Odd) SecondEncoder02N2_3Join
theorem SecondEncoder02N2_7Even : (word 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856) + (word 497622956 0 0 0 0 0 0 0) * (word 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086) = (word 183992993 1721537206 2112474189 410334018 1394899900 1505313466 706698039 2045562496) := by
  exact scalar_horner_cells 497622956 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086 183992993 1721537206 2112474189 410334018 1394899900 1505313466 706698039 2045562496
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (673330393755628999) 183992993 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (364187142768877097) 1721537206 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (33420727470019675) 2112474189 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (806079964659427416) 410334018 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (117572987311428536) 1394899900 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (628766117229599699) 1505313466 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (414472453475949111) 706698039 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (382838800923792072) 2045562496 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_7Odd : (word 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752) + (word 497622956 0 0 0 0 0 0 0) * (word 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067) = (word 1529745111 739343598 1835159993 563168981 1335138653 1099549029 2075607280 521225604) := by
  exact scalar_horner_cells 497622956 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067 1529745111 739343598 1835159993 563168981 1335138653 1099549029 2075607280 521225604
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (449395469021669695) 1529745111 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (713680959203080916) 739343598 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1003391375603452786) 1835159993 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (283908473399278676) 563168981 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (467401107742360500) 1335138653 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (367850515172953397) 1099549029 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (459714287405156742) 2075607280 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (453545540290519804) 521225604 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_7Join : (word 183992993 1721537206 2112474189 410334018 1394899900 1505313466 706698039 2045562496) + (word 667237054 0 0 0 0 0 0 0) * (word 1529745111 739343598 1835159993 563168981 1335138653 1099549029 2075607280 521225604) = (word 1867170675 79458959 666885639 1806369771 1450722998 666080561 804807665 381251710) := by
  exact scalar_horner_cells 667237054 183992993 1721537206 2112474189 410334018 1394899900 1505313466 706698039 2045562496 1529745111 739343598 1835159993 563168981 1335138653 1099549029 2075607280 521225604 1867170675 79458959 666885639 1806369771 1450722998 666080561 804807665 381251710
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1020702621418535987) 1867170675 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (493317445944817498) 79458959 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1224486749460454811) 666885639 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (375767212196955992) 1806369771 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (890853982904148162) 1450722998 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (733659856343834032) 666080561 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1384922087474851159) 804807665 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (347781038527893112) 381251710 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_7 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) (word 497622956 0 0 0 0 0 0 0) = (word 1867170675 79458959 666885639 1806369771 1450722998 666080561 804807665 381251710) := by
  rw [natural_eval_four (n := 1),SecondEncoder02Double4,SecondEncoder02Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 667237054 0 0 0 0 0 0 0)*b) SecondEncoder02N2_7Even SecondEncoder02N2_7Odd) SecondEncoder02N2_7Join
theorem SecondEncoder02N2_11Even : (word 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563) + (word 497622956 0 0 0 0 0 0 0) * (word 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138) = (word 1499935993 1457767229 1847722602 1087457488 1414728739 1431255643 2127145246 662067227) := by
  exact scalar_horner_cells 497622956 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138 1499935993 1457767229 1847722602 1087457488 1414728739 1431255643 2127145246 662067227
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (666796098402473456) 1499935993 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (534364368147505182) 1457767229 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (259165189577934767) 1847722602 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (950927911272876293) 1087457488 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (298001475270712989) 1414728739 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (619092396963024857) 1431255643 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1005218502226945873) 2127145246 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1013686396001692491) 662067227 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_11Odd : (word 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091) + (word 497622956 0 0 0 0 0 0 0) * (word 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183) = (word 1215885442 205771419 178920272 304994993 922454917 1635646673 1109837711 2135592058) := by
  exact scalar_horner_cells 497622956 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183 1215885442 205771419 178920272 304994993 922454917 1635646673 1109837711 2135592058
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (692970492096484999) 1215885442 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (230368435104576733) 205771419 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (180606454383170070) 178920272 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (839408161283735588) 304994993 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (39710832583598576) 922454917 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (901793705021037472) 1635646673 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (217892539567083351) 1109837711 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (65393720307607039) 2135592058 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_11Join : (word 1499935993 1457767229 1847722602 1087457488 1414728739 1431255643 2127145246 662067227) + (word 667237054 0 0 0 0 0 0 0) * (word 1215885442 205771419 178920272 304994993 922454917 1635646673 1109837711 2135592058) = (word 37072418 17285238 443722448 1765846458 1376720828 1043845926 1331751449 1544362139) := by
  exact scalar_horner_cells 667237054 1499935993 1457767229 1847722602 1087457488 1414728739 1431255643 2127145246 662067227 1215885442 205771419 178920272 304994993 922454917 1635646673 1109837711 2135592058 37072418 17285238 443722448 1765846458 1376720828 1043845926 1331751449 1544362139
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (811283821821503861) 37072418 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (137298316868726855) 17285238 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (119382237037881290) 443722448 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (203503961701528110) 1765846458 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (615496102681623257) 1376720828 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1091364068908676985) 1043845926 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (740524846832888640) 1331751449 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1424946153987784359) 1544362139 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_11 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) (word 497622956 0 0 0 0 0 0 0) = (word 37072418 17285238 443722448 1765846458 1376720828 1043845926 1331751449 1544362139) := by
  rw [natural_eval_four (n := 1),SecondEncoder02Double4,SecondEncoder02Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 667237054 0 0 0 0 0 0 0)*b) SecondEncoder02N2_11Even SecondEncoder02N2_11Odd) SecondEncoder02N2_11Join
theorem SecondEncoder02N2_15Even : (word 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518) + (word 497622956 0 0 0 0 0 0 0) * (word 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376) = (word 1330841992 1943367414 878345815 1176075987 1783968151 1487214883 303330525 1494299566) := by
  exact scalar_horner_cells 497622956 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376 1330841992 1943367414 878345815 1176075987 1783968151 1487214883 303330525 1494299566
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (882530527294539739) 1330841992 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (921176330085864699) 1943367414 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (808592628368611563) 878345815 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (452676744223721632) 1176075987 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1035951434561245417) 1783968151 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (522439732935061709) 1487214883 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (728783036582863934) 303330525 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (46948426423966974) 1494299566 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_15Odd : (word 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715) + (word 497622956 0 0 0 0 0 0 0) * (word 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641) = (word 619762041 1013052977 267105414 154980661 1085763629 939397457 2129076641 1806989522) := by
  exact scalar_horner_cells 497622956 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641 619762041 1013052977 267105414 154980661 1085763629 939397457 2129076641 1806989522
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (16037520164707685) 619762041 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1021312321236572647) 1013052977 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (782828495497682889) 267105414 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (953201300953623076) 154980661 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (158201479227988317) 1085763629 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (109164984935016286) 939397457 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (584841852409844864) 2129076641 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (571123679306081511) 1806989522 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_15Join : (word 1330841992 1943367414 878345815 1176075987 1783968151 1487214883 303330525 1494299566) + (word 667237054 0 0 0 0 0 0 0) * (word 619762041 1013052977 267105414 154980661 1085763629 939397457 2129076641 1806989522) = (word 1981494975 1942562002 1178676958 2085259710 1134641457 853343553 781245073 1165190538) := by
  exact scalar_horner_cells 667237054 1330841992 1943367414 878345815 1176075987 1783968151 1487214883 303330525 1494299566 619762041 1013052977 267105414 154980661 1085763629 939397457 2129076641 1806989522 1981494975 1942562002 1178676958 2085259710 1134641457 853343553 781245073 1165190538
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (413528199748709206) 1981494975 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (675946485862777172) 1942562002 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (178222630423156171) 1178676958 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (103408840848688681) 2085259710 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (724461726938277117) 1134641457 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (626800793230986561) 853343553 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1420598825984386139) 781245073 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1205690366762447754) 1165190538 2147483647).mpr (by norm_num))
theorem SecondEncoder02N2_15 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) (word 497622956 0 0 0 0 0 0 0) = (word 1981494975 1942562002 1178676958 2085259710 1134641457 853343553 781245073 1165190538) := by
  rw [natural_eval_four (n := 1),SecondEncoder02Double4,SecondEncoder02Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 667237054 0 0 0 0 0 0 0)*b) SecondEncoder02N2_15Even SecondEncoder02N2_15Odd) SecondEncoder02N2_15Join
theorem SecondEncoder02N1_3Even : (word 1048124056 19093604 146318382 726852192 1720260137 657590292 1331611404 1806096922) + (word 1095095341 0 0 0 0 0 0 0) * (word 1867170675 79458959 666885639 1806369771 1450722998 666080561 804807665 381251710) = (word 1379426264 387395363 477664634 668975958 627211324 348368914 708262548 1458866434) := by
  exact scalar_horner_cells 1095095341 1048124056 19093604 146318382 726852192 1720260137 657590292 1331611404 1806096922 1867170675 79458959 666885639 1806369771 1450722998 666080561 804807665 381251710 1379426264 387395363 477664634 668975958 627211324 348368914 708262548 1458866434
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2044729908092449231) 1379426264 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (87015135820703623) 387395363 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (730303356395026281) 477664634 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1978147121072189103) 668975958 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1588679997911612455) 627211324 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (729421719739356593) 348368914 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (881341125674200169) 708262548 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (417506973175380032) 1458866434 2147483647).mpr (by norm_num))
theorem SecondEncoder02N1_3Odd : (word 37072418 17285238 443722448 1765846458 1376720828 1043845926 1331751449 1544362139) + (word 1095095341 0 0 0 0 0 0 0) * (word 1981494975 1942562002 1178676958 2085259710 1134641457 853343553 781245073 1165190538) = (word 1258928628 1736863854 308358459 436462665 1695934844 239018911 1168859098 755545794) := by
  exact scalar_horner_cells 1095095341 37072418 17285238 443722448 1765846458 1376720828 1043845926 1331751449 1544362139 1981494975 1942562002 1178676958 2085259710 1134641457 853343553 781245073 1165190538 1258928628 1736863854 308358459 436462665 1695934844 239018911 1168859098 755545794
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2169925915374483893) 1258928628 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2127290598011117920) 1736863854 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1290763645693575126) 308358459 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2283558194961857568) 436462665 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1242540574642872665) 1695934844 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (934492550206532499) 239018911 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (855537840953256342) 1168859098 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1275994731085445597) 755545794 2147483647).mpr (by norm_num))
theorem SecondEncoder02N1_3Join : (word 1379426264 387395363 477664634 668975958 627211324 348368914 708262548 1458866434) + (word 382419709 0 0 0 0 0 0 0) * (word 1258928628 1736863854 308358459 436462665 1695934844 239018911 1168859098 755545794) = (word 1990124196 1033513104 1195008587 790113409 294682001 1542937579 2106671039 931802505) := by
  exact scalar_horner_cells 382419709 1379426264 387395363 477664634 668975958 627211324 348368914 708262548 1458866434 1258928628 1736863854 308358459 436462665 1695934844 239018911 1168859098 755545794 1990124196 1033513104 1195008587 790113409 294682001 1542937579 2106671039 931802505
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (481439120950955516) 1990124196 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (664210970006693849) 1033513104 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (117922352636133065) 1195008587 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (166911926007640443) 790113409 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (648558910152651720) 294682001 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (91405542738485813) 1542937579 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (446994756827425030) 2106671039 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (288935604136520380) 931802505 2147483647).mpr (by norm_num))
theorem SecondEncoder02N1_3 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) (word 1095095341 0 0 0 0 0 0 0) = (word 1990124196 1033513104 1195008587 790113409 294682001 1542937579 2106671039 931802505) := by
  rw [natural_eval_four (n := 4),SecondEncoder02Double2,SecondEncoder02Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+0) = 3+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder02N2_3]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+1) = 7+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder02N2_7]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+2) = 11+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder02N2_11]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+3) = 15+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder02N2_15]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 382419709 0 0 0 0 0 0 0)*b) SecondEncoder02N1_3Even SecondEncoder02N1_3Odd) SecondEncoder02N1_3Join
theorem SecondEncoder02N0_0Even : (word 1858460628 842336198 1323243788 1132737567 1939250960 1539478889 386504350 1102060253) + (word 1128482360 0 0 0 0 0 0 0) * (word 1072198962 1518741747 208970759 1047473747 1236989853 1766002952 724502094 1712433984) = (word 1565945561 787168320 916291155 1275661049 1074222421 2105470189 203922249 834926015) := by
  exact scalar_horner_cells 1128482360 1858460628 842336198 1323243788 1132737567 1939250960 1539478889 386504350 1102060253 1072198962 1518741747 208970759 1047473747 1236989853 1766002952 724502094 1712433984 1565945561 787168320 916291155 1275661049 1074222421 2105470189 203922249 834926015
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1209957616885770948) 1565945561 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1713873271727419118) 787168320 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (235819816610555028) 916291155 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1182055647185340487) 1275661049 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1395921230548744040) 1074222421 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1992903180579405609) 2105470189 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (817587833248566190) 203922249 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1932451544710582493) 834926015 2147483647).mpr (by norm_num))
theorem SecondEncoder02N0_0Odd : (word 756337225 900808098 1453140164 804030456 1778853956 1731716470 1786544396 1369871571) + (word 1128482360 0 0 0 0 0 0 0) * (word 1990124196 1033513104 1195008587 790113409 294682001 1542937579 2106671039 931802505) = (word 219199753 1150324442 1649551938 451146233 489038587 1749750505 128561949 593397101) := by
  exact scalar_horner_cells 1128482360 756337225 900808098 1453140164 804030456 1778853956 1731716470 1786544396 1369871571 1990124196 1033513104 1195008587 790113409 294682001 1542937579 2106671039 931802505 219199753 1150324442 1649551938 451146233 489038587 1749750505 128561949 593397101
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2245820050151519785) 219199753 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1166301307593653538) 1150324442 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1348546111931165484) 1649551938 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (891629045259995696) 451146233 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (332543441716856316) 489038587 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1741177842214322910) 1749750505 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2377341107620916436) 128561949 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1051522691266183371) 593397101 2147483647).mpr (by norm_num))
theorem SecondEncoder02N0_0Join : (word 1565945561 787168320 916291155 1275661049 1074222421 2105470189 203922249 834926015) + (word 265714236 0 0 0 0 0 0 0) * (word 219199753 1150324442 1649551938 451146233 489038587 1749750505 128561949 593397101) = (word 462680340 1570271038 660158978 457191543 940602843 952627933 628761115 2013234363) := by
  exact scalar_horner_cells 265714236 1565945561 787168320 916291155 1275661049 1074222421 2105470189 203922249 834926015 219199753 1150324442 1649551938 451146233 489038587 1749750505 128561949 593397101 462680340 1570271038 660158978 457191543 940602843 952627933 628761115 2013234363
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (58244496465729269) 462680340 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (305657581045324632) 1570271038 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (438309433864280523) 660158978 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (119875977901534037) 457191543 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (129944515593446953) 940602843 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (464933620732159369) 952627933 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (34160740261128213) 628761115 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (157674058171755851) 2013234363 2147483647).mpr (by norm_num))
theorem SecondEncoder02N0_0 : naturalEval (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) (word 1128482360 0 0 0 0 0 0 0) = (word 462680340 1570271038 660158978 457191543 940602843 952627933 628761115 2013234363) := by
  rw [natural_eval_four (n := 16),SecondEncoder02Double0,SecondEncoder02Twice0]
  have hl0 : laneCoefficients 16 0 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+0) = 0+4*j.val
    omega
  rw [hl0]
  rw [SecondEncoder02N1_0]
  have hl1 : laneCoefficients 16 1 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+1) = 1+4*j.val
    omega
  rw [hl1]
  rw [SecondEncoder02N1_1]
  have hl2 : laneCoefficients 16 2 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+2) = 2+4*j.val
    omega
  rw [hl2]
  rw [SecondEncoder02N1_2]
  have hl3 : laneCoefficients 16 3 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+3) = 3+4*j.val
    omega
  rw [hl3]
  rw [SecondEncoder02N1_3]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 265714236 0 0 0 0 0 0 0)*b) SecondEncoder02N0_0Even SecondEncoder02N0_0Odd) SecondEncoder02N0_0Join
theorem SecondEncoder02Actual : ConcreteProjection.secondEncoder FinalMessageValues
    (parentIndex (pinnedQueries ⟨2,by omega⟩)) = Second02Value := by
  unfold ConcreteProjection.secondEncoder
  change naturalEval FinalMessageValues (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine16X ⟨4746,by omega⟩)) = _
  rw [SecondEncoder02X]
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1128482360:ZMod AspisCircleGroupOrder.P) = (word 1128482360 0 0 0 0 0 0 0) from embedded_scalar_word 1128482360,Second02Value]
  simpa only [Nat.one_mul,Nat.zero_add] using SecondEncoder02N0_0
#print axioms SecondEncoder02X
#print axioms SecondEncoder02Actual
end AspisRefine.PinnedArithmetic
