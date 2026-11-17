import AspisPinnedSecondGeometry21
import AspisPinnedNaturalEvalCells
import AspisPinnedScalarHornerCells
import R1NaturalEmbedding
import AspisPinnedFinalCoordinates
import AspisPinnedSecondValue16
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 AspisCircleTensorBinding AspisCircleGroupOrder
open AspisRefine.Pinned
attribute [local irreducible] naturalEval FinalMessageValues word
theorem CirclePower322412544 : (g^(322412544:Nat)).val = (150886027,1366302942) := by
  exact circle_power_even 161206272 770270429 1093294449 150886027 1366302942 CirclePower161206272 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-601976218422369560) 150886027 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1684264768509097242) 1366302942 2147483647).mpr (by norm_num))
theorem SecondEncoder16X : AspisV5FriReleasedLineGeometry.storedLine16X ⟨63076,by omega⟩ = (150886027:ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine16X AspisV5FriReleasedLineGeometry.storedLine16Point AspisV5FriReleasedLineGeometry.line16Point
  change AspisCircleGroupOrder.X (g^(322412544:Int)) = _
  exact circle_nat_coordinate 322412544 150886027 1366302942 CirclePower322412544
theorem SecondEncoder16Double0 : doubledFactor ((word 150886027 0 0 0 0 0 0 0)) 1 = (word 326035283 0 0 0 0 0 0 0) := by
  have h : doubledFactor (150886027 : ZMod AspisCircleGroupOrder.P) 1 = 326035283 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (45533186287689457) 326035283 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (150886027:ZMod AspisCircleGroupOrder.P) = (word 150886027 0 0 0 0 0 0 0) from embedded_scalar_word 150886027,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (326035283:ZMod AspisCircleGroupOrder.P) = (word 326035283 0 0 0 0 0 0 0) from embedded_scalar_word 326035283] at hm
  exact hm
theorem SecondEncoder16Double1 : doubledFactor ((word 326035283 0 0 0 0 0 0 0)) 1 = (word 1654416216 0 0 0 0 0 0 0) := by
  have h : doubledFactor (326035283 : ZMod AspisCircleGroupOrder.P) 1 = 1654416216 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (212598011521780177) 1654416216 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (326035283:ZMod AspisCircleGroupOrder.P) = (word 326035283 0 0 0 0 0 0 0) from embedded_scalar_word 326035283,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1654416216:ZMod AspisCircleGroupOrder.P) = (word 1654416216 0 0 0 0 0 0 0) from embedded_scalar_word 1654416216] at hm
  exact hm
theorem SecondEncoder16Double2 : doubledFactor ((word 1654416216 0 0 0 0 0 0 0)) 1 = (word 1267387106 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1654416216 : ZMod AspisCircleGroupOrder.P) 1 = 1267387106 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5474186031527517311) 1267387106 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1654416216:ZMod AspisCircleGroupOrder.P) = (word 1654416216 0 0 0 0 0 0 0) from embedded_scalar_word 1654416216,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1267387106:ZMod AspisCircleGroupOrder.P) = (word 1267387106 0 0 0 0 0 0 0) from embedded_scalar_word 1267387106] at hm
  exact hm
theorem SecondEncoder16Double3 : doubledFactor ((word 1267387106 0 0 0 0 0 0 0)) 1 = (word 1779259270 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1267387106 : ZMod AspisCircleGroupOrder.P) 1 = 1779259270 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3212540152910110471) 1779259270 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1267387106:ZMod AspisCircleGroupOrder.P) = (word 1267387106 0 0 0 0 0 0 0) from embedded_scalar_word 1267387106,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1779259270:ZMod AspisCircleGroupOrder.P) = (word 1779259270 0 0 0 0 0 0 0) from embedded_scalar_word 1779259270] at hm
  exact hm
theorem SecondEncoder16Double4 : doubledFactor ((word 1779259270 0 0 0 0 0 0 0)) 1 = (word 583854332 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1779259270 : ZMod AspisCircleGroupOrder.P) 1 = 583854332 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6331527099761865799) 583854332 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1779259270:ZMod AspisCircleGroupOrder.P) = (word 1779259270 0 0 0 0 0 0 0) from embedded_scalar_word 1779259270,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (583854332:ZMod AspisCircleGroupOrder.P) = (word 583854332 0 0 0 0 0 0 0) from embedded_scalar_word 583854332] at hm
  exact hm
theorem SecondEncoder16Double5 : doubledFactor ((word 583854332 0 0 0 0 0 0 0)) 1 = (word 1044363195 0 0 0 0 0 0 0) := by
  have h : doubledFactor (583854332 : ZMod AspisCircleGroupOrder.P) 1 = 1044363195 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (681771761990332447) 1044363195 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (583854332:ZMod AspisCircleGroupOrder.P) = (word 583854332 0 0 0 0 0 0 0) from embedded_scalar_word 583854332,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1044363195:ZMod AspisCircleGroupOrder.P) = (word 1044363195 0 0 0 0 0 0 0) from embedded_scalar_word 1044363195] at hm
  exact hm
theorem SecondEncoder16Twice0 : doubledFactor (word 150886027 0 0 0 0 0 0 0) 2 = (word 1654416216 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder16Double0,SecondEncoder16Double1]
theorem SecondEncoder16Twice2 : doubledFactor (word 1654416216 0 0 0 0 0 0 0) 2 = (word 1779259270 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder16Double2,SecondEncoder16Double3]
theorem SecondEncoder16Twice4 : doubledFactor (word 1779259270 0 0 0 0 0 0 0) 2 = (word 1044363195 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder16Double4,SecondEncoder16Double5]
theorem SecondEncoder16N2_0Even : (word 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200) + (word 1779259270 0 0 0 0 0 0 0) * (word 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909) = (word 989962503 353386998 1085291726 712855211 1909148343 1051579975 487003533 1610563405) := by
  exact scalar_horner_cells 1779259270 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909 989962503 353386998 1085291726 712855211 1909148343 1051579975 487003533 1610563405
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1337280377699675697) 989962503 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1437767375346224727) 353386998 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2819888233539418621) 1085291726 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (63716104659833792) 712855211 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2422453289784097242) 1909148343 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1891572359755556915) 1051579975 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (384295907821911902) 487003533 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3275786964939530630) 1610563405 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_0Odd : (word 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927) + (word 1779259270 0 0 0 0 0 0 0) * (word 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409) = (word 1042469372 1908916891 893574191 1380425936 949257885 156007809 184811129 1169362962) := by
  exact scalar_horner_cells 1779259270 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409 1042469372 1908916891 893574191 1380425936 949257885 156007809 184811129 1169362962
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2318153358257117591) 1042469372 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1663131876402823001) 1908916891 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1243427334262867722) 893574191 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2040129040343868341) 1380425936 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1062775965493824613) 949257885 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3166651975540937501) 156007809 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3064021558826160057) 184811129 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1961237298465186357) 1169362962 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_0Join : (word 989962503 353386998 1085291726 712855211 1909148343 1051579975 487003533 1610563405) + (word 583854332 0 0 0 0 0 0 0) * (word 1042469372 1908916891 893574191 1380425936 949257885 156007809 184811129 1169362962) = (word 1363766646 1719893939 133863696 1859836430 1820073144 1594457454 1895689899 136217994) := by
  exact scalar_horner_cells 583854332 989962503 353386998 1085291726 712855211 1909148343 1051579975 487003533 1610563405 1042469372 1908916891 893574191 1380425936 949257885 156007809 184811129 1169362962 1363766646 1719893939 133863696 1859836430 1820073144 1594457454 1895689899 136217994
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (608650259809482007) 1363766646 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1114529396591708810) 1719893939 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (521717163464037138) 133863696 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (805967663451609963) 1859836430 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (554228330251556163) 1820073144 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (91085836162058563) 1594457454 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (107902778755464361) 1895689899 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (682737632654614789) 136217994 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_0 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) (word 1779259270 0 0 0 0 0 0 0) = (word 1363766646 1719893939 133863696 1859836430 1820073144 1594457454 1895689899 136217994) := by
  rw [natural_eval_four (n := 1),SecondEncoder16Double4,SecondEncoder16Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 583854332 0 0 0 0 0 0 0)*b) SecondEncoder16N2_0Even SecondEncoder16N2_0Odd) SecondEncoder16N2_0Join
theorem SecondEncoder16N2_4Even : (word 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626) + (word 1779259270 0 0 0 0 0 0 0) * (word 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860) = (word 904114580 1811451793 1262547129 242470025 1233859700 115560984 490156800 143900668) := by
  exact scalar_horner_cells 1779259270 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860 904114580 1811451793 1262547129 242470025 1233859700 115560984 490156800 143900668
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2539412367102973284) 904114580 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2933506156599754484) 1811451793 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4353249115243062) 1262547129 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2699156946875392678) 242470025 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3559496243258291841) 1233859700 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1118137249118714441) 115560984 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1658320399218253764) 490156800 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (370244035065741826) 143900668 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_4Odd : (word 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811) + (word 1779259270 0 0 0 0 0 0 0) * (word 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635) = (word 1690876410 1050867748 2079971669 604435327 185002395 1746837620 79150901 795648897) := by
  exact scalar_horner_cells 1779259270 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635 1690876410 1050867748 2079971669 604435327 185002395 1746837620 79150901 795648897
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2239781817234103958) 1690876410 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3451690444429540300) 1050867748 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3292266194422785027) 2079971669 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2377101979350245423) 604435327 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (130458021127517145) 185002395 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3191486395001192581) 1746837620 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1422043641542575332) 79150901 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (890728569204089261) 795648897 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_4Join : (word 904114580 1811451793 1262547129 242470025 1233859700 115560984 490156800 143900668) + (word 583854332 0 0 0 0 0 0 0) * (word 1690876410 1050867748 2079971669 604435327 185002395 1746837620 79150901 795648897) = (word 1453587565 1526530729 1570291195 1123424994 680599084 657536315 820236133 627204573) := by
  exact scalar_horner_cells 583854332 904114580 1811451793 1262547129 242470025 1233859700 115560984 490156800 143900668 1690876410 1050867748 2079971669 604435327 185002395 1746837620 79150901 795648897 1453587565 1526530729 1570291195 1123424994 680599084 657536315 820236133 627204573
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (987225517759222700) 1453587565 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (613553688840336129) 1526530729 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1214400470645467237) 1570291195 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (352902184325256589) 1123424994 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (108014450984984840) 680599084 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1019898711853130824) 657536315 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (46212596920709932) 820236133 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (464543055408372472) 627204573 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_4 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) (word 1779259270 0 0 0 0 0 0 0) = (word 1453587565 1526530729 1570291195 1123424994 680599084 657536315 820236133 627204573) := by
  rw [natural_eval_four (n := 1),SecondEncoder16Double4,SecondEncoder16Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 583854332 0 0 0 0 0 0 0)*b) SecondEncoder16N2_4Even SecondEncoder16N2_4Odd) SecondEncoder16N2_4Join
theorem SecondEncoder16N2_8Even : (word 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522) + (word 1779259270 0 0 0 0 0 0 0) * (word 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864) = (word 332290626 1469352225 1250682155 472501480 22266519 643341291 1138948958 1191383298) := by
  exact scalar_horner_cells 1779259270 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864 332290626 1469352225 1250682155 472501480 22266519 643341291 1138948958 1191383298
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3615492172657507406) 332290626 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2111099500905645442) 1469352225 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (656082791864608134) 1250682155 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (619155755361791782) 472501480 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2238932857297776498) 22266519 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2008978444982285674) 643341291 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (212565710704778392) 1138948958 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1897891141548096802) 1191383298 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_8Odd : (word 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772) + (word 1779259270 0 0 0 0 0 0 0) * (word 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549) = (word 978241265 1994744867 1803077636 148678088 1801020763 130906984 1886315297 2135312729) := by
  exact scalar_horner_cells 1779259270 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549 978241265 1994744867 1803077636 148678088 1801020763 130906984 1886315297 2135312729
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1336028929445181562) 978241265 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3659601720357575523) 1994744867 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2086437717432844267) 1803077636 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (455891788208887667) 148678088 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2644931049316943822) 1801020763 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2001368187626645473) 130906984 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (195862860671169194) 1886315297 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (524789941833920002) 2135312729 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_8Join : (word 332290626 1469352225 1250682155 472501480 22266519 643341291 1138948958 1191383298) + (word 583854332 0 0 0 0 0 0 0) * (word 978241265 1994744867 1803077636 148678088 1801020763 130906984 1886315297 2135312729) = (word 2005588996 1448745008 320637530 2036533658 685873398 896755907 1841162639 707942345) := by
  exact scalar_horner_cells 583854332 332290626 1469352225 1250682155 472501480 22266519 643341291 1138948958 1191383298 978241265 1994744867 1803077636 148678088 1801020763 130906984 1886315297 2135312729 2005588996 1448745008 320637530 2036533658 685873398 896755907 1841162639 707942345
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (571150400643700606) 2005588996 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1164640433302066069) 1448745008 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1052734689961601307) 320637530 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (86806346224778696) 2036533658 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1051533774521761835) 685873398 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (76430610340795979) 896755907 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1101333358810265562) 1841162639 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1246711588192775326) 707942345 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_8 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) (word 1779259270 0 0 0 0 0 0 0) = (word 2005588996 1448745008 320637530 2036533658 685873398 896755907 1841162639 707942345) := by
  rw [natural_eval_four (n := 1),SecondEncoder16Double4,SecondEncoder16Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 583854332 0 0 0 0 0 0 0)*b) SecondEncoder16N2_8Even SecondEncoder16N2_8Odd) SecondEncoder16N2_8Join
theorem SecondEncoder16N2_12Even : (word 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325) + (word 1779259270 0 0 0 0 0 0 0) * (word 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738) = (word 2114954864 1603285359 753891356 1534842370 1808649687 676694475 955238635 332245775) := by
  exact scalar_horner_cells 1779259270 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738 2114954864 1603285359 753891356 1534842370 1808649687 676694475 955238635 332245775
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1371610451837568400) 2114954864 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1404017394750852268) 1603285359 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2125037740653554426) 753891356 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (236662663758364450) 1534842370 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2916776898209569682) 1808649687 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (319421992551311507) 676694475 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3361501776894419150) 955238635 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3168490208834105585) 332245775 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_12Odd : (word 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223) + (word 1779259270 0 0 0 0 0 0 0) * (word 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288) = (word 1994377062 414608723 456906395 2095714125 871513527 1201635287 2111704211 1948501536) := by
  exact scalar_horner_cells 1779259270 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288 1994377062 414608723 456906395 2095714125 871513527 1201635287 2111704211 1948501536
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1865064552704225982) 1994377062 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1008684594955242172) 414608723 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (750859570207041793) 456906395 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1525976397465475176) 2095714125 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (719768706107308561) 871513527 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2892501796143958457) 1201635287 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2456647375745090824) 2111704211 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3441596810477289983) 1948501536 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_12Join : (word 2114954864 1603285359 753891356 1534842370 1808649687 676694475 955238635 332245775) + (word 583854332 0 0 0 0 0 0 0) * (word 1994377062 414608723 456906395 2095714125 871513527 1201635287 2111704211 1948501536) = (word 1621499093 823331815 1463725729 2098385477 539223808 905920502 138796021 329588633) := by
  exact scalar_horner_cells 583854332 2114954864 1603285359 753891356 1534842370 1808649687 676694475 955238635 332245775 1994377062 414608723 456906395 2095714125 871513527 1201635287 2111704211 1948501536 1621499093 823331815 1463725729 2098385477 539223808 905920502 138796021 329588633
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1164425689405087448) 1621499093 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (242071100611823395) 823331815 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (266766778793144496) 1463725729 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1223591772049681870) 2098385477 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (508836949944198651) 539223808 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (701579968475707759) 905920502 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1232927652450230687) 138796021 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1137641063034499727) 329588633 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_12 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) (word 1779259270 0 0 0 0 0 0 0) = (word 1621499093 823331815 1463725729 2098385477 539223808 905920502 138796021 329588633) := by
  rw [natural_eval_four (n := 1),SecondEncoder16Double4,SecondEncoder16Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 583854332 0 0 0 0 0 0 0)*b) SecondEncoder16N2_12Even SecondEncoder16N2_12Odd) SecondEncoder16N2_12Join
theorem SecondEncoder16N1_0Even : (word 1363766646 1719893939 133863696 1859836430 1820073144 1594457454 1895689899 136217994) + (word 1654416216 0 0 0 0 0 0 0) * (word 1453587565 1526530729 1570291195 1123424994 680599084 657536315 820236133 627204573) = (word 1399964236 479765967 1761821848 958904893 1461332811 61811164 163016388 1195483226) := by
  exact scalar_horner_cells 1654416216 1363766646 1719893939 133863696 1859836430 1820073144 1594457454 1895689899 136217994 1453587565 1526530729 1570291195 1123424994 680599084 657536315 820236133 627204573 1399964236 479765967 1761821848 958904893 1461332811 61811164 163016388 1195483226
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2404838840275720686) 1399964236 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2525517193999795403) 479765967 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2597915216983881816) 1761821848 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1858612529393139134) 958904893 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1125994162984419288) 1461332811 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1087838743739341494) 61811164 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1357011961280022627) 163016388 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1037657416456773762) 1195483226 2147483647).mpr (by norm_num))
theorem SecondEncoder16N1_0Odd : (word 2005588996 1448745008 320637530 2036533658 685873398 896755907 1841162639 707942345) + (word 1654416216 0 0 0 0 0 0 0) * (word 1621499093 823331815 1463725729 2098385477 539223808 905920502 138796021 329588633) = (word 1410099142 1729302274 495151745 731068755 1951449733 1248783690 595385535 680250384) := by
  exact scalar_horner_cells 1654416216 2005588996 1448745008 320637530 2036533658 685873398 896755907 1841162639 707942345 1621499093 823331815 1463725729 2098385477 539223808 905920502 138796021 329588633 1410099142 1729302274 495151745 731068755 1951449733 1248783690 595385535 680250384
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2682634395694081084) 1410099142 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1362133507333457048) 1729302274 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2421611582154658994) 495151745 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3471602962604228690) 731068755 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (892100612694343926) 1951449733 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1498769569812416339) 1248783690 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (229626389699839175) 595385535 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (545276779752415073) 680250384 2147483647).mpr (by norm_num))
theorem SecondEncoder16N1_0Join : (word 1399964236 479765967 1761821848 958904893 1461332811 61811164 163016388 1195483226) + (word 1267387106 0 0 0 0 0 0 0) * (word 1410099142 1729302274 495151745 731068755 1951449733 1248783690 595385535 680250384) = (word 1956512382 254568523 1862669656 768693989 1463437342 78298572 1829284247 708724488) := by
  exact scalar_horner_cells 1267387106 1399964236 479765967 1761821848 958904893 1461332811 61811164 163016388 1195483226 1410099142 1729302274 495151745 731068755 1951449733 1248783690 595385535 680250384 1956512382 254568523 1862669656 768693989 1463437342 78298572 1829284247 708724488
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1787141472152427288) 1956512382 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2191695404923845011) 254568523 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (627548938888221818) 1862669656 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (926547114645377923) 768693989 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2473242231072675509) 1463437342 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1582692346950912304) 78298572 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (754583950320928098) 1829284247 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (862140566728631930) 708724488 2147483647).mpr (by norm_num))
theorem SecondEncoder16N1_0 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) (word 1654416216 0 0 0 0 0 0 0) = (word 1956512382 254568523 1862669656 768693989 1463437342 78298572 1829284247 708724488) := by
  rw [natural_eval_four (n := 4),SecondEncoder16Double2,SecondEncoder16Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+0) = 0+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder16N2_0]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+1) = 4+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder16N2_4]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+2) = 8+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder16N2_8]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+3) = 12+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder16N2_12]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1267387106 0 0 0 0 0 0 0)*b) SecondEncoder16N1_0Even SecondEncoder16N1_0Odd) SecondEncoder16N1_0Join
theorem SecondEncoder16N2_1Even : (word 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410) + (word 1779259270 0 0 0 0 0 0 0) * (word 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958) = (word 305009031 1755767325 1133755312 1425359326 547709233 1737193835 1158412694 1687220989) := by
  exact scalar_horner_cells 1779259270 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958 305009031 1755767325 1133755312 1425359326 547709233 1737193835 1158412694 1687220989
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2206790982357082141) 305009031 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1197508564179620538) 1755767325 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2038769352236165079) 1133755312 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1853116139954377535) 1425359326 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1331880725048052804) 547709233 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2272228100458304149) 1737193835 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1455399937027521670) 1158412694 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (611042041519619070) 1687220989 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_1Odd : (word 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642) + (word 1779259270 0 0 0 0 0 0 0) * (word 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752) = (word 986176103 1281530199 1798307336 554556727 1524114599 1754187438 922061386 572411333) := by
  exact scalar_horner_cells 1779259270 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752 986176103 1281530199 1798307336 554556727 1524114599 1754187438 922061386 572411333
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1044291392665007981) 986176103 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2451278240595654706) 1281530199 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (578511252823829554) 1798307336 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3495573565737554416) 554556727 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2671212303951858119) 1524114599 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2419996052940893057) 1754187438 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1670165524310019302) 922061386 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3071522382437798682) 572411333 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_1Join : (word 305009031 1755767325 1133755312 1425359326 547709233 1737193835 1158412694 1687220989) + (word 583854332 0 0 0 0 0 0 0) * (word 986176103 1281530199 1798307336 554556727 1524114599 1754187438 922061386 572411333) = (word 1424332400 1220879530 1619878561 233141512 1785177382 1127877463 2046582407 488813560) := by
  exact scalar_horner_cells 583854332 305009031 1755767325 1133755312 1425359326 547709233 1737193835 1158412694 1687220989 986176103 1281530199 1798307336 554556727 1524114599 1754187438 922061386 572411333 1424332400 1220879530 1619878561 233141512 1785177382 1127877463 2046582407 488813560
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (575783190156437227) 1424332400 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (748226960030739393) 1220879530 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1049949529524734864) 1619878561 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (323780348824050690) 233141512 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (889860911638302101) 1785177382 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1024189936553475251) 1127877463 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (538349535744436846) 2046582407 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (334204838145165545) 488813560 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_1 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) (word 1779259270 0 0 0 0 0 0 0) = (word 1424332400 1220879530 1619878561 233141512 1785177382 1127877463 2046582407 488813560) := by
  rw [natural_eval_four (n := 1),SecondEncoder16Double4,SecondEncoder16Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 583854332 0 0 0 0 0 0 0)*b) SecondEncoder16N2_1Even SecondEncoder16N2_1Odd) SecondEncoder16N2_1Join
theorem SecondEncoder16N2_5Even : (word 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055) + (word 1779259270 0 0 0 0 0 0 0) * (word 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331) = (word 596938152 442702632 780561438 1132395833 1578067702 1212244915 829592718 1424128192) := by
  exact scalar_horner_cells 1779259270 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331 596938152 442702632 780561438 1132395833 1578067702 1212244915 829592718 1424128192
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2430121490866339946) 596938152 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (902445164467247351) 442702632 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1306921744770019152) 780561438 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2246935129800936968) 1132395833 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2013309128011545342) 1578067702 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (119783709874210407) 1212244915 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2762694258363495673) 829592718 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3093205465543732425) 1424128192 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_5Odd : (word 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285) + (word 1779259270 0 0 0 0 0 0 0) * (word 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097) = (word 1834326558 639196410 798425420 1368536181 947193367 632498072 1950539981 1981975897) := by
  exact scalar_horner_cells 1779259270 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097 1834326558 639196410 798425420 1368536181 947193367 632498072 1950539981 1981975897
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2812908180143779826) 1834326558 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1507300551069751615) 639196410 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1660926169068694066) 798425420 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2964105648495458225) 1368536181 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (341935865632091232) 947193367 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (880617992692563148) 632498072 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1892547131399177632) 1950539981 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3800722160803433475) 1981975897 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_5Join : (word 596938152 442702632 780561438 1132395833 1578067702 1212244915 829592718 1424128192) + (word 583854332 0 0 0 0 0 0 0) * (word 1834326558 639196410 798425420 1368536181 947193367 632498072 1950539981 1981975897) = (word 1092958096 1831922615 232316560 2086540241 1987294333 131993086 1006209093 67670017) := by
  exact scalar_horner_cells 583854332 596938152 442702632 780561438 1132395833 1578067702 1212244915 829592718 1424128192 1834326558 639196410 798425420 1368536181 947193367 632498072 1950539981 1981975897 1092958096 1831922615 232316560 2086540241 1987294333 131993086 1006209093 67670017
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1070979507787887408) 1092958096 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (373197593420050752) 1831922615 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (466164141026480878) 232316560 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (799025778907981925) 2086540241 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (553022952142683546) 1987294333 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (369286740531092819) 131993086 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1138831218475640410) 1006209093 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1157185214807163996) 67670017 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_5 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) (word 1779259270 0 0 0 0 0 0 0) = (word 1092958096 1831922615 232316560 2086540241 1987294333 131993086 1006209093 67670017) := by
  rw [natural_eval_four (n := 1),SecondEncoder16Double4,SecondEncoder16Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 583854332 0 0 0 0 0 0 0)*b) SecondEncoder16N2_5Even SecondEncoder16N2_5Odd) SecondEncoder16N2_5Join
theorem SecondEncoder16N2_9Even : (word 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041) + (word 1779259270 0 0 0 0 0 0 0) * (word 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747) = (word 2068549194 138889801 1323219372 1897519982 1730669092 988955997 76131624 1247834100) := by
  exact scalar_horner_cells 1779259270 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747 2068549194 138889801 1323219372 1897519982 1730669092 988955997 76131624 1247834100
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1635749948234717816) 2068549194 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (888954549486412641) 138889801 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3445362267808199735) 1323219372 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1202664593100925256) 1897519982 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1922931518670940694) 1730669092 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1020474235654462859) 988955997 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2319647973696837138) 76131624 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2796591231587677731) 1247834100 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_9Odd : (word 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742) + (word 1779259270 0 0 0 0 0 0 0) * (word 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285) = (word 1518948776 1657478285 1715600477 788918532 39734666 954198563 1895107858 731048118) := by
  exact scalar_horner_cells 1779259270 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285 1518948776 1657478285 1715600477 788918532 39734666 954198563 1895107858 731048118
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3331723422736580622) 1518948776 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3034942340353395864) 1657478285 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (591127641857836403) 1715600477 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (463861135022883463) 788918532 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3522775734136830414) 39734666 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2288524927870629771) 954198563 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3629362736736559286) 1895107858 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3180698679535906692) 731048118 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_9Join : (word 2068549194 138889801 1323219372 1897519982 1730669092 988955997 76131624 1247834100) + (word 583854332 0 0 0 0 0 0 0) * (word 1518948776 1657478285 1715600477 788918532 39734666 954198563 1895107858 731048118) = (word 116758785 1867466802 1416669068 1096259187 1356735792 1827077733 917030528 2059614815) := by
  exact scalar_horner_cells 583854332 2068549194 138889801 1323219372 1897519982 1730669092 988955997 76131624 1247834100 1518948776 1657478285 1715600477 788918532 39734666 954198563 1895107858 731048118 116758785 1867466802 1416669068 1096259187 1356735792 1827077733 917030528 2059614815
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (886844825022246826) 116758785 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (967725877032070421) 1867466802 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1001660771800935736) 1416669068 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (460613504400800606) 1096259187 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (23199258605342204) 1356735792 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (557112965584680913) 1827077733 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1106466932576672480) 917030528 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (426825611842581276) 2059614815 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_9 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) (word 1779259270 0 0 0 0 0 0 0) = (word 116758785 1867466802 1416669068 1096259187 1356735792 1827077733 917030528 2059614815) := by
  rw [natural_eval_four (n := 1),SecondEncoder16Double4,SecondEncoder16Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 583854332 0 0 0 0 0 0 0)*b) SecondEncoder16N2_9Even SecondEncoder16N2_9Odd) SecondEncoder16N2_9Join
theorem SecondEncoder16N2_13Even : (word 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509) + (word 1779259270 0 0 0 0 0 0 0) * (word 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963) = (word 1721110918 1995625313 131939905 924522132 1927109666 1868434613 1522196875 1533248208) := by
  exact scalar_horner_cells 1779259270 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963 1721110918 1995625313 131939905 924522132 1927109666 1868434613 1522196875 1533248208
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3484117070212361598) 1721110918 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3263963620443879460) 1995625313 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2963489585740145177) 131939905 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3371151138149211745) 924522132 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3374029160228286680) 1927109666 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1178814023360451198) 1868434613 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (577223554780984836) 1522196875 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2890933280862253519) 1533248208 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_13Odd : (word 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964) + (word 1779259270 0 0 0 0 0 0 0) * (word 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140) = (word 1918345120 1976118178 1742457386 775742292 1459702403 1276734022 733308659 1169158327) := by
  exact scalar_horner_cells 1779259270 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140 1918345120 1976118178 1742457386 775742292 1459702403 1276734022 733308659 1169158327
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (676021458787644354) 1918345120 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1006109952602559563) 1976118178 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2111055288785426167) 1742457386 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1981872135575623402) 775742292 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3642981094042917505) 1459702403 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2109302829994601159) 1276734022 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (424950968961593764) 733308659 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2008113185692020764) 1169158327 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_13Join : (word 1721110918 1995625313 131939905 924522132 1927109666 1868434613 1522196875 1533248208) + (word 583854332 0 0 0 0 0 0 0) * (word 1918345120 1976118178 1742457386 775742292 1459702403 1276734022 733308659 1169158327) = (word 1880524083 564303219 1025701025 1150365402 565513550 1898622173 572430531 427858469) := by
  exact scalar_horner_cells 583854332 1721110918 1995625313 131939905 924522132 1927109666 1868434613 1522196875 1533248208 1918345120 1976118178 1742457386 775742292 1459702403 1276734022 733308659 1169158327 1880524083 564303219 1025701025 1150365402 565513550 1898622173 572430531 427858469
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1120034110304170758) 1880524083 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1153765160764872409) 564303219 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1017341293273436057) 1025701025 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (452920498624331076) 1150365402 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (852253573349469462) 565513550 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (745426691424917917) 1898622173 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (428145438772457663) 572430531 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (682618155546070772) 427858469 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_13 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) (word 1779259270 0 0 0 0 0 0 0) = (word 1880524083 564303219 1025701025 1150365402 565513550 1898622173 572430531 427858469) := by
  rw [natural_eval_four (n := 1),SecondEncoder16Double4,SecondEncoder16Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 583854332 0 0 0 0 0 0 0)*b) SecondEncoder16N2_13Even SecondEncoder16N2_13Odd) SecondEncoder16N2_13Join
theorem SecondEncoder16N1_1Even : (word 1424332400 1220879530 1619878561 233141512 1785177382 1127877463 2046582407 488813560) + (word 1654416216 0 0 0 0 0 0 0) * (word 1092958096 1831922615 232316560 2086540241 1987294333 131993086 1006209093 67670017) = (word 1276999270 1113640297 1268156822 621941307 308762178 533705754 968243263 1971065633) := by
  exact scalar_horner_cells 1654416216 1424332400 1220879530 1619878561 233141512 1785177382 1127877463 2046582407 488813560 1092958096 1831922615 232316560 2086540241 1987294333 131993086 1006209093 67670017 1276999270 1113640297 1268156822 621941307 308762178 533705754 968243263 1971065633
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1808207598855217136) 1276999270 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3030762481934004370) 1113640297 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (384348285729215521) 1268156822 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3452006010280089568) 621941307 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3287811972265281310) 308762178 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (218371503006160039) 533705754 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1664688642192434495) 968243263 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (111954373950609232) 1971065633 2147483647).mpr (by norm_num))
theorem SecondEncoder16N1_1Odd : (word 116758785 1867466802 1416669068 1096259187 1356735792 1827077733 917030528 2059614815) + (word 1654416216 0 0 0 0 0 0 0) * (word 1880524083 564303219 1025701025 1150365402 565513550 1898622173 572430531 427858469) = (word 1269058549 284930920 1078228797 772337003 2092936961 474403215 492687171 650519715) := by
  exact scalar_horner_cells 1654416216 116758785 1867466802 1416669068 1096259187 1356735792 1827077733 917030528 2059614815 1880524083 564303219 1025701025 1150365402 565513550 1898622173 572430531 427858469 1269058549 284930920 1078228797 772337003 2092936961 474403215 492687171 650519715
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3111169537610488713) 1269058549 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (933592398122066106) 284930920 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1696936409944490468) 1078228797 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1903183176490418019) 772337003 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (935594788844462592) 2092936961 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3141111312895435101) 474403215 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (947038353936921224) 492687171 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (707855991326148119) 650519715 2147483647).mpr (by norm_num))
theorem SecondEncoder16N1_1Join : (word 1276999270 1113640297 1268156822 621941307 308762178 533705754 968243263 1971065633) + (word 1267387106 0 0 0 0 0 0 0) * (word 1269058549 284930920 1078228797 772337003 2092936961 474403215 492687171 650519715) = (word 483270713 339420321 1508752636 1143160421 1591751698 1685434957 411360902 554773908) := by
  exact scalar_horner_cells 1267387106 1276999270 1113640297 1268156822 621941307 308762178 533705754 968243263 1971065633 1269058549 284930920 1078228797 772337003 2092936961 474403215 492687171 650519715 483270713 339420321 1508752636 1143160421 1591751698 1685434957 411360902 554773908
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1608388443038668464) 483270713 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (361117775222357817) 339420321 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1366533275903848304) 1508752636 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (978849959710824625) 1143160421 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2652561318350987044) 1591751698 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (601252518269651544) 1685434957 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (624425368785260389) 411360902 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (824460300960860423) 554773908 2147483647).mpr (by norm_num))
theorem SecondEncoder16N1_1 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) (word 1654416216 0 0 0 0 0 0 0) = (word 483270713 339420321 1508752636 1143160421 1591751698 1685434957 411360902 554773908) := by
  rw [natural_eval_four (n := 4),SecondEncoder16Double2,SecondEncoder16Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+0) = 1+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder16N2_1]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+1) = 5+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder16N2_5]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+2) = 9+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder16N2_9]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+3) = 13+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder16N2_13]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1267387106 0 0 0 0 0 0 0)*b) SecondEncoder16N1_1Even SecondEncoder16N1_1Odd) SecondEncoder16N1_1Join
theorem SecondEncoder16N2_2Even : (word 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473) + (word 1779259270 0 0 0 0 0 0 0) * (word 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432) = (word 821508487 1912363545 321041744 886588514 899648167 206699243 1814235723 972332586) := by
  exact scalar_horner_cells 1779259270 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432 821508487 1912363545 321041744 886588514 899648167 206699243 1814235723 972332586
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2155879469215172510) 821508487 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3571148114395779461) 1912363545 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3542096741426960607) 321041744 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3156706992387163088) 886588514 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (313025897415269341) 899648167 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2290726982624568015) 206699243 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1141627919449409845) 1814235723 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1889008309298948113) 972332586 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_2Odd : (word 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874) + (word 1779259270 0 0 0 0 0 0 0) * (word 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147) = (word 519296458 238563807 1323191701 2101014795 542687945 1868189127 964091631 1858313947) := by
  exact scalar_horner_cells 1779259270 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147 519296458 238563807 1323191701 2101014795 542687945 1868189127 964091631 1858313947
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3077463110278784256) 519296458 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3515789087416189638) 238563807 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (831011267166444773) 1323191701 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3310281421873609271) 2101014795 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1268091598062120347) 542687945 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1614720946349344125) 1868189127 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1142325051920624069) 964091631 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2293305328304698564) 1858313947 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_2Join : (word 821508487 1912363545 321041744 886588514 899648167 206699243 1814235723 972332586) + (word 583854332 0 0 0 0 0 0 0) * (word 519296458 238563807 1323191701 2101014795 542687945 1868189127 964091631 1858313947) = (word 1545539100 1041316430 1584622193 304063775 1887227031 109912595 725788371 1427946834) := by
  exact scalar_horner_cells 583854332 821508487 1912363545 321041744 886588514 899648167 206699243 1814235723 972332586 519296458 238563807 1323191701 2101014795 542687945 1868189127 964091631 1858313947 1545539100 1041316430 1584622193 304063775 1887227031 109912595 725788371 1427946834
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (303193487417064543) 1545539100 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (139286514087725469) 1041316430 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (772551207016340476) 1584622193 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1226686590543430454) 304063775 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (316850708512075907) 1887227031 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1090750315000947407) 109912595 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (562889077018531215) 725788371 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1084984649144300990) 1427946834 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_2 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) (word 1779259270 0 0 0 0 0 0 0) = (word 1545539100 1041316430 1584622193 304063775 1887227031 109912595 725788371 1427946834) := by
  rw [natural_eval_four (n := 1),SecondEncoder16Double4,SecondEncoder16Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 583854332 0 0 0 0 0 0 0)*b) SecondEncoder16N2_2Even SecondEncoder16N2_2Odd) SecondEncoder16N2_2Join
theorem SecondEncoder16N2_6Even : (word 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071) + (word 1779259270 0 0 0 0 0 0 0) * (word 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243) = (word 43037435 1642343257 1918261922 915403589 1953398621 837051033 588101311 1890074707) := by
  exact scalar_horner_cells 1779259270 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243 43037435 1642343257 1918261922 915403589 1953398621 837051033 588101311 1890074707
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2491665294291393078) 43037435 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (752066180176702192) 1642343257 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3110459440579556831) 1918261922 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (183717267718442882) 915403589 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (190492498058344328) 1953398621 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2098835612007351004) 837051033 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1962988128416421924) 588101311 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1431309539221581681) 1890074707 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_6Odd : (word 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363) + (word 1779259270 0 0 0 0 0 0 0) * (word 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641) = (word 1261870993 345046085 2055660323 1709649161 1913280602 1915555460 1850985103 1886060040) := by
  exact scalar_horner_cells 1779259270 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641 1261870993 345046085 2055660323 1709649161 1913280602 1915555460 1850985103 1886060040
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3605873985174198527) 1261870993 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2401510611082623466) 345046085 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1149983971834839675) 2055660323 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (340701454139545780) 1709649161 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2397228294035538813) 1913280602 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3554721752137547089) 1915555460 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3780977201736996120) 1850985103 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2741323691870959433) 1886060040 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_6Join : (word 43037435 1642343257 1918261922 915403589 1953398621 837051033 588101311 1890074707) + (word 583854332 0 0 0 0 0 0 0) * (word 1261870993 345046085 2055660323 1709649161 1913280602 1915555460 1850985103 1886060040) = (word 183506959 1003386569 338273132 936442371 292050814 597756934 856527789 757199570) := by
  exact scalar_horner_cells 583854332 43037435 1642343257 1918261922 915403589 1953398621 837051033 588101311 1890074707 1261870993 345046085 2055660323 1709649161 1913280602 1915555460 1850985103 1886060040 183506959 1003386569 338273132 936442371 292050814 597756934 856527789 757199570
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (736748845731229111) 183506959 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (201456653109233477) 1003386569 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1200206186622331158) 338273132 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (998186069765419041) 936442371 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1117077169762666485) 292050814 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1118405354344303753) 597756934 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1080705671442117507) 856527789 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1101184326656167987) 757199570 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_6 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) (word 1779259270 0 0 0 0 0 0 0) = (word 183506959 1003386569 338273132 936442371 292050814 597756934 856527789 757199570) := by
  rw [natural_eval_four (n := 1),SecondEncoder16Double4,SecondEncoder16Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 583854332 0 0 0 0 0 0 0)*b) SecondEncoder16N2_6Even SecondEncoder16N2_6Odd) SecondEncoder16N2_6Join
theorem SecondEncoder16N2_10Even : (word 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547) + (word 1779259270 0 0 0 0 0 0 0) * (word 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058) = (word 385196904 38951355 134155709 1205819012 1662029591 1384257471 1393469242 318688179) := by
  exact scalar_horner_cells 1779259270 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058 385196904 38951355 134155709 1205819012 1662029591 1384257471 1393469242 318688179
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1917242025690714234) 385196904 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3319090891652778641) 38951355 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2878291537154510830) 134155709 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (336939459570646326) 1205819012 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2451315635108899309) 1662029591 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2381909964087466691) 1384257471 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (404601457532455287) 1393469242 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2569052992375395207) 318688179 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_10Odd : (word 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010) + (word 1779259270 0 0 0 0 0 0 0) * (word 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762) = (word 155232924 804616789 355381046 984596415 594936939 1040538719 1771040362 1389647667) := by
  exact scalar_horner_cells 1779259270 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762 155232924 804616789 355381046 984596415 594936939 1040538719 1771040362 1389647667
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1640973221403875765) 155232924 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2357503960036042652) 804616789 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2223815749577049581) 355381046 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1609015899606941920) 984596415 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3761114892301611080) 594936939 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2313144818652510837) 1040538719 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (177956334453356987) 1771040362 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3610105960458157750) 1389647667 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_10Join : (word 385196904 38951355 134155709 1205819012 1662029591 1384257471 1393469242 318688179) + (word 583854332 0 0 0 0 0 0 0) * (word 155232924 804616789 355381046 984596415 594936939 1040538719 1771040362 1389647667) = (word 2081354288 26855532 25609829 214814819 69598779 101700412 1509466223 1681119807) := by
  exact scalar_horner_cells 583854332 385196904 38951355 134155709 1205819012 1662029591 1384257471 1393469242 318688179 155232924 804616789 355381046 984596415 594936939 1040538719 1771040362 1389647667 2081354288 26855532 25609829 214814819 69598779 101700412 1509466223 1681119807
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (90633415531623672) 2081354288 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (469778997896531303) 26855532 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (207490763351946981) 25609829 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (574860883375238792) 214814819 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (347356510763999339) 69598779 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (607523040086138179) 101700412 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1034029588894017426) 1509466223 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (811351810650331623) 1681119807 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_10 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) (word 1779259270 0 0 0 0 0 0 0) = (word 2081354288 26855532 25609829 214814819 69598779 101700412 1509466223 1681119807) := by
  rw [natural_eval_four (n := 1),SecondEncoder16Double4,SecondEncoder16Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 583854332 0 0 0 0 0 0 0)*b) SecondEncoder16N2_10Even SecondEncoder16N2_10Odd) SecondEncoder16N2_10Join
theorem SecondEncoder16N2_14Even : (word 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597) + (word 1779259270 0 0 0 0 0 0 0) * (word 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208) = (word 481420038 631501402 754638593 1116221468 1792768822 912091243 548595305 1252420711) := by
  exact scalar_horner_cells 1779259270 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208 481420038 631501402 754638593 1116221468 1792768822 912091243 548595305 1252420711
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1787276485121705481) 481420038 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1819465456959086071) 631501402 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2785664033287145893) 754638593 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2549036850002538775) 1116221468 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2592746191664245085) 1792768822 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (282057196815598942) 912091243 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2870377016652702984) 548595305 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1737920330215309757) 1252420711 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_14Odd : (word 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824) + (word 1779259270 0 0 0 0 0 0 0) * (word 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825) = (word 100165473 728630339 1197096250 204855020 2101729185 1058536889 813010341 1043007742) := by
  exact scalar_horner_cells 1779259270 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825 100165473 728630339 1197096250 204855020 2101729185 1058536889 813010341 1043007742
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1521170067222419237) 100165473 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1674398637439103714) 728630339 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1820255518905895866) 1197096250 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2495211820746558223) 204855020 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1886336022580207205) 2101729185 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1709184900733042816) 1058536889 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2741101243704335239) 813010341 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3293543821601734574) 1043007742 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_14Join : (word 481420038 631501402 754638593 1116221468 1792768822 912091243 548595305 1252420711) + (word 583854332 0 0 0 0 0 0 0) * (word 100165473 728630339 1197096250 204855020 2101729185 1058536889 813010341 1043007742) = (word 1607669946 1895799763 1122625038 833583499 1600175694 1652437760 863021571 1954048657) := by
  exact scalar_horner_cells 583854332 481420038 631501402 754638593 1116221468 1792768822 912091243 548595305 1252420711 100165473 728630339 1197096250 204855020 2101729185 1058536889 813010341 1043007742 1607669946 1895799763 1122625038 833583499 1600175694 1652437760 863021571 1954048657
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (58482045809299074) 1607669946 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (425413980483279950) 1895799763 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (698929832138093593) 1122625038 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (119605491975168108) 833583499 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1227103691145848242) 1600175694 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (618031349136544391) 1652437760 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (474679610102242517) 863021571 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (608964589728659055) 1954048657 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_14 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) (word 1779259270 0 0 0 0 0 0 0) = (word 1607669946 1895799763 1122625038 833583499 1600175694 1652437760 863021571 1954048657) := by
  rw [natural_eval_four (n := 1),SecondEncoder16Double4,SecondEncoder16Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 583854332 0 0 0 0 0 0 0)*b) SecondEncoder16N2_14Even SecondEncoder16N2_14Odd) SecondEncoder16N2_14Join
theorem SecondEncoder16N1_2Even : (word 1545539100 1041316430 1584622193 304063775 1887227031 109912595 725788371 1427946834) + (word 1654416216 0 0 0 0 0 0 0) * (word 183506959 1003386569 338273132 936442371 292050814 597756934 856527789 757199570) = (word 1736855498 663285604 1682890517 1031336084 1617019281 1219128133 1456084615 2020380114) := by
  exact scalar_horner_cells 1654416216 1545539100 1041316430 1584622193 304063775 1887227031 109912595 725788371 1427946834 183506959 1003386569 338273132 936442371 292050814 597756934 856527789 757199570 1736855498 663285604 1682890517 1031336084 1617019281 1219128133 1456084615 2020380114
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (303596890263986244) 1736855498 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1660019011711519334) 663285604 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (559644556602530705) 1682890517 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1549265444235951911) 1031336084 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (483173604464826855) 1617019281 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (988938764945954339) 1219128133 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1417053464302014795) 1456084615 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1252723248784173954) 2020380114 2147483647).mpr (by norm_num))
theorem SecondEncoder16N1_2Odd : (word 2081354288 26855532 25609829 214814819 69598779 101700412 1509466223 1681119807) + (word 1654416216 0 0 0 0 0 0 0) * (word 1607669946 1895799763 1122625038 833583499 1600175694 1652437760 863021571 1954048657) = (word 509219509 1146860667 905583191 1780180645 1409428653 252399752 31938014 1256525270) := by
  exact scalar_horner_cells 1654416216 2081354288 26855532 25609829 214814819 69598779 101700412 1509466223 1681119807 1607669946 1895799763 1122625038 833583499 1600175694 1652437760 863021571 1954048657 509219509 1146860667 905583191 1780180645 1409428653 252399752 31938014 1256525270
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2659755230719598624) 509219509 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3136441870223012340) 1146860667 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1857289067380426037) 905583191 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1379094058350434603) 1780180645 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2647356616672252683) 1409428653 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2733819826176416572) 252399752 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1427796883329661559) 31938014 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3232809786674941719) 1256525270 2147483647).mpr (by norm_num))
theorem SecondEncoder16N1_2Join : (word 1736855498 663285604 1682890517 1031336084 1617019281 1219128133 1456084615 2020380114) + (word 1267387106 0 0 0 0 0 0 0) * (word 509219509 1146860667 905583191 1780180645 1409428653 252399752 31938014 1256525270) = (word 1950963138 1485647090 866375813 1933106204 929305081 1214497936 1670425920 656215171) := by
  exact scalar_horner_cells 1267387106 1736855498 663285604 1682890517 1031336084 1617019281 1219128133 1456084615 2020380114 509219509 1146860667 905583191 1780180645 1409428653 252399752 31938014 1256525270 1950963138 1485647090 866375813 1933106204 929305081 1214497936 1670425920 656215171
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (645378241567106452) 1950963138 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1453516422397645306) 1485647090 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1147724461366625763) 866375813 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2256177996855099454) 1933106204 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1786291703256167499) 929305081 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (319888192461525845) 1214497936 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (40477828590932099) 1670425920 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1592503927581548734) 656215171 2147483647).mpr (by norm_num))
theorem SecondEncoder16N1_2 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) (word 1654416216 0 0 0 0 0 0 0) = (word 1950963138 1485647090 866375813 1933106204 929305081 1214497936 1670425920 656215171) := by
  rw [natural_eval_four (n := 4),SecondEncoder16Double2,SecondEncoder16Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+0) = 2+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder16N2_2]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+1) = 6+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder16N2_6]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+2) = 10+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder16N2_10]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+3) = 14+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder16N2_14]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1267387106 0 0 0 0 0 0 0)*b) SecondEncoder16N1_2Even SecondEncoder16N1_2Odd) SecondEncoder16N1_2Join
theorem SecondEncoder16N2_3Even : (word 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197) + (word 1779259270 0 0 0 0 0 0 0) * (word 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545) = (word 1871365999 1922251483 489439150 266934463 710343498 465689951 1507460089 931200587) := by
  exact scalar_horner_cells 1779259270 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545 1871365999 1922251483 489439150 266934463 710343498 465689951 1507460089 931200587
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1345170083176301903) 1871365999 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3360689026168002849) 1922251483 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3509722895188372204) 489439150 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3684093097461418608) 266934463 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1185125216795371796) 710343498 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2550642490662614453) 465689951 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1908891394917697217) 1507460089 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1721893363083785347) 931200587 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_3Odd : (word 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592) + (word 1779259270 0 0 0 0 0 0 0) * (word 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735) = (word 1903198846 373151185 24755846 588148451 559754648 384897997 229404400 276711208) := by
  exact scalar_horner_cells 1779259270 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735 1903198846 373151185 24755846 588148451 559754648 384897997 229404400 276711208
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2194593927527856997) 1903198846 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1370599618805703586) 373151185 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (527339211118265878) 24755846 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (232570072229080164) 588148451 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2893258296008857449) 559754648 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (319060645923652574) 384897997 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1791227796798111374) 229404400 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3234790742722721042) 276711208 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_3Join : (word 1871365999 1922251483 489439150 266934463 710343498 465689951 1507460089 931200587) + (word 583854332 0 0 0 0 0 0 0) * (word 1903198846 373151185 24755846 588148451 559754648 384897997 229404400 276711208) = (word 1741481964 198124652 81522409 856157303 26461762 849077863 1595435365 1822899160) := by
  exact scalar_horner_cells 583854332 1871365999 1922251483 489439150 266934463 710343498 465689951 1507460089 931200587 1903198846 373151185 24755846 588148451 559754648 384897997 229404400 276711208 1741481964 198124652 81522409 856157303 26461762 849077863 1595435365 1822899160
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1111190892765866871) 1741481964 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (217865937775434903) 198124652 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (14453808418864022) 81522409 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (343393021242374195) 856157303 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (326815176802278634) 26461762 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (224724363392262955) 849077863 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (133938754227320889) 1595435365 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (161559038434953643) 1822899160 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_3 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) (word 1779259270 0 0 0 0 0 0 0) = (word 1741481964 198124652 81522409 856157303 26461762 849077863 1595435365 1822899160) := by
  rw [natural_eval_four (n := 1),SecondEncoder16Double4,SecondEncoder16Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 583854332 0 0 0 0 0 0 0)*b) SecondEncoder16N2_3Even SecondEncoder16N2_3Odd) SecondEncoder16N2_3Join
theorem SecondEncoder16N2_7Even : (word 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856) + (word 1779259270 0 0 0 0 0 0 0) * (word 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086) = (word 1800778796 242881740 1821586084 1465886847 1769890359 689110161 439934391 193871715) := by
  exact scalar_horner_cells 1779259270 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086 1800778796 242881740 1821586084 1465886847 1769890359 689110161 439934391 193871715
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2407504174972623767) 1800778796 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1302157266146144903) 242881740 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (119496370729132035) 1821586084 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2882152503630150562) 1465886847 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (420384195698974674) 1769890359 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2248163852928471639) 689110161 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1481953245186684023) 439934391 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1368846584775705076) 193871715 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_7Odd : (word 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752) + (word 1779259270 0 0 0 0 0 0 0) * (word 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067) = (word 1892229911 2027924229 571222070 2072472082 1652074818 872599348 1194281682 168639204) := by
  exact scalar_horner_cells 1779259270 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067 1892229911 2027924229 571222070 2072472082 1652074818 872599348 1194281682 168639204
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1606821075590577301) 1892229911 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2551778298473230678) 2027924229 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3587642780328422402) 571222070 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1015119533508824678) 2072472082 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1671200539143442736) 1652074818 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1315255714431720191) 872599348 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1643716183977884800) 1194281682 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1621659722011288842) 168639204 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_7Join : (word 1800778796 242881740 1821586084 1465886847 1769890359 689110161 439934391 193871715) + (word 583854332 0 0 0 0 0 0 0) * (word 1892229911 2027924229 571222070 2072472082 1652074818 872599348 1194281682 168639204) = (word 1545540093 1350295457 893744084 884611854 1896251311 2066879984 524769600 643723993) := by
  exact scalar_horner_cells 583854332 1800778796 242881740 1821586084 1465886847 1769890359 689110161 439934391 193871715 1892229911 2027924229 571222070 2072472082 1652074818 872599348 1194281682 168639204 1545540093 1350295457 893744084 884611854 1896251311 2066879984 524769600 643723993
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1104786632478103248) 1545540093 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1184012346312291768) 1350295457 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (333510481925093324) 893744084 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1210021804490646071) 884611854 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (964571041047301935) 1896251311 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (509470910119285697) 2066879984 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (697286534103880815) 524769600 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (98460729994303443) 643723993 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_7 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) (word 1779259270 0 0 0 0 0 0 0) = (word 1545540093 1350295457 893744084 884611854 1896251311 2066879984 524769600 643723993) := by
  rw [natural_eval_four (n := 1),SecondEncoder16Double4,SecondEncoder16Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 583854332 0 0 0 0 0 0 0)*b) SecondEncoder16N2_7Even SecondEncoder16N2_7Odd) SecondEncoder16N2_7Join
theorem SecondEncoder16N2_11Even : (word 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563) + (word 1779259270 0 0 0 0 0 0 0) * (word 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138) = (word 1717910024 1967965129 754814671 1889768051 142973427 1776199796 503991320 804974491) := by
  exact scalar_horner_cells 1779259270 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138 1717910024 1967965129 754814671 1889768051 142973427 1776199796 503991320 804974491
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2384140688829244258) 1717910024 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1910628806285389372) 1967965129 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (926649502356820271) 754814671 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3400058779411461007) 1889768051 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1065509294758343637) 142973427 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2213575303428457071) 1776199796 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3594175702540756115) 503991320 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3624452797755401823) 804974491 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_11Odd : (word 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091) + (word 1779259270 0 0 0 0 0 0 0) * (word 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183) = (word 55167634 754797720 1089105543 1605436813 638170769 365856723 1950356376 1694305161) := by
  exact scalar_horner_cells 1779259270 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183 55167634 754797720 1089105543 1605436813 638170769 365856723 1950356376 1694305161
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2477727678757894701) 55167634 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (823686219205486615) 754797720 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (645761418359866714) 1089105543 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3001318033494073306) 1605436813 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (141986751032383020) 638170769 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3224378597482426706) 365856723 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (779078445272425513) 1950356376 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (233816346142420501) 1694305161 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_11Join : (word 1717910024 1967965129 754814671 1889768051 142973427 1776199796 503991320 804974491) + (word 583854332 0 0 0 0 0 0 0) * (word 55167634 754797720 1089105543 1605436813 638170769 365856723 1950356376 1694305161) = (word 1406783270 292108120 455533784 1347225351 258748901 1414879510 194671781 1780962467) := by
  exact scalar_horner_cells 583854332 1717910024 1967965129 754814671 1889768051 142973427 1776199796 503991320 804974491 55167634 754797720 1089105543 1605436813 638170769 365856723 1950356376 1694305161 1406783270 292108120 455533784 1347225351 258748901 1414879510 194671781 1780962467
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (32209863815000512) 1406783270 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (440691920573688169) 292108120 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (635878990040576947) 455533784 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (937341239912091967) 1347225351 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (372598768179394735) 258748901 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (213607034391073832) 1414879510 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1138724019575412152) 194671781 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (989227408784781943) 1780962467 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_11 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) (word 1779259270 0 0 0 0 0 0 0) = (word 1406783270 292108120 455533784 1347225351 258748901 1414879510 194671781 1780962467) := by
  rw [natural_eval_four (n := 1),SecondEncoder16Double4,SecondEncoder16Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 583854332 0 0 0 0 0 0 0)*b) SecondEncoder16N2_11Even SecondEncoder16N2_11Odd) SecondEncoder16N2_11Join
theorem SecondEncoder16N2_15Even : (word 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518) + (word 1779259270 0 0 0 0 0 0 0) * (word 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376) = (word 1908056404 811106125 1576044744 2020882874 2003497330 1890413978 1220666385 245282225) := by
  exact scalar_horner_cells 1779259270 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376 1908056404 811106125 1576044744 2020882874 2003497330 1890413978 1220666385 245282225
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3155502776921190199) 1908056404 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3293681496546442127) 811106125 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2891136574591976957) 1576044744 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1618553328638604896) 2020882874 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3704061819486994495) 2003497330 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1867992068879846355) 1890413978 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2605776030940445972) 1220666385 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (167864886363551038) 245282225 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_15Odd : (word 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715) + (word 1779259270 0 0 0 0 0 0 0) * (word 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641) = (word 1966447959 530854548 1730656620 660487469 406917409 1431501480 1440244593 2140275572) := by
  exact scalar_horner_cells 1779259270 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641 1966447959 530854548 1730656620 660487469 406917409 1431501480 1440244593 2140275572
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (57342419546287127) 1966447959 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3651719425264528291) 530854548 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2799016484137305113) 1730656620 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3408187319466171534) 660487469 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (565652054929694217) 406917409 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (390321243221234804) 1431501480 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2091111899911300366) 1440244593 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2042062343321700785) 2140275572 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_15Join : (word 1908056404 811106125 1576044744 2020882874 2003497330 1890413978 1220666385 245282225) + (word 583854332 0 0 0 0 0 0 0) * (word 1966447959 530854548 1730656620 660487469 406917409 1431501480 1440244593 2140275572) = (word 2018130830 576368053 523280236 1698252832 1575080532 1184304413 994383575 1083850165) := by
  exact scalar_horner_cells 583854332 1908056404 811106125 1576044744 2020882874 2003497330 1890413978 1220666385 245282225 1966447959 530854548 1730656620 660487469 406917409 1431501480 1440244593 2140275572 2018130830 576368053 523280236 1698252832 1575080532 1184304413 994383575 1083850165
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1148119161422764792) 2018130830 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (309941728322808061) 576368053 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1010451366367522584) 523280236 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (385628472028248582) 1698252832 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (237580494014363118) 1575080532 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (835788342252825338) 1184304413 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (840893045983293261) 994383575 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1249609164631260129) 1083850165 2147483647).mpr (by norm_num))
theorem SecondEncoder16N2_15 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) (word 1779259270 0 0 0 0 0 0 0) = (word 2018130830 576368053 523280236 1698252832 1575080532 1184304413 994383575 1083850165) := by
  rw [natural_eval_four (n := 1),SecondEncoder16Double4,SecondEncoder16Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 583854332 0 0 0 0 0 0 0)*b) SecondEncoder16N2_15Even SecondEncoder16N2_15Odd) SecondEncoder16N2_15Join
theorem SecondEncoder16N1_3Even : (word 1741481964 198124652 81522409 856157303 26461762 849077863 1595435365 1822899160) + (word 1654416216 0 0 0 0 0 0 0) * (word 1545540093 1350295457 893744084 884611854 1896251311 2066879984 524769600 643723993) = (word 764691720 1140618091 381746805 1285458875 48720081 125312604 842772214 1330893378) := by
  exact scalar_horner_cells 1654416216 1741481964 198124652 81522409 856157303 26461762 849077863 1595435365 1822899160 1545540093 1350295457 893744084 884611854 1896251311 2066879984 524769600 643723993 764691720 1140618091 381746805 1285458875 48720081 125312604 842772214 1330893378
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2556966594078830052) 764691720 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2233950700650055364) 1140618091 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1478624705605188553) 381746805 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1463516196979581767) 1285458875 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3137188918556120938) 48720081 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3419479762904498407) 125312604 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (868187337499268965) 842772214 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1064987414470369648) 1330893378 2147483647).mpr (by norm_num))
theorem SecondEncoder16N1_3Odd : (word 1406783270 292108120 455533784 1347225351 258748901 1414879510 194671781 1780962467) + (word 1654416216 0 0 0 0 0 0 0) * (word 2018130830 576368053 523280236 1698252832 1575080532 1184304413 994383575 1083850165) = (word 1704591204 814043836 928762750 1146993056 1155961827 1348597498 165462846 1528467257) := by
  exact scalar_horner_cells 1654416216 1406783270 292108120 455533784 1347225351 258748901 1414879510 194671781 1780962467 2018130830 576368053 523280236 1698252832 1575080532 1184304413 994383575 1083850165 1704591204 814043836 928762750 1146993056 1155961827 1348597498 165462846 1528467257
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3338828372568322550) 1704591204 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (953552653559655568) 814043836 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (865723308406240760) 928762750 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2809617025475949063) 1146993056 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2605838773905455813) 1155961827 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1959332426962440718) 1348597498 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1645124311598723981) 165462846 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1793139290471238107) 1528467257 2147483647).mpr (by norm_num))
theorem SecondEncoder16N1_3Join : (word 764691720 1140618091 381746805 1285458875 48720081 125312604 842772214 1330893378) + (word 1267387106 0 0 0 0 0 0 0) * (word 1704591204 814043836 928762750 1146993056 1155961827 1348597498 165462846 1528467257) = (word 384502279 384995459 552853411 879605544 690939307 1527380685 141362109 1330091401) := by
  exact scalar_horner_cells 1267387106 764691720 1140618091 381746805 1285458875 48720081 125312604 842772214 1330893378 1704591204 814043836 928762750 1146993056 1155961827 1348597498 165462846 1528467257 384502279 384995459 552853411 879605544 690939307 1527380685 141362109 1330091401
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2160376913715307344) 384502279 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1031708662605796707) 384995459 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1177101934264848305) 552853411 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1453684211131394811) 879605544 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1465051114616722743) 690939307 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1709195080274373392) 1527380685 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (209705478385235890) 141362109 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1937159694795881620) 1330091401 2147483647).mpr (by norm_num))
theorem SecondEncoder16N1_3 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) (word 1654416216 0 0 0 0 0 0 0) = (word 384502279 384995459 552853411 879605544 690939307 1527380685 141362109 1330091401) := by
  rw [natural_eval_four (n := 4),SecondEncoder16Double2,SecondEncoder16Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+0) = 3+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder16N2_3]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+1) = 7+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder16N2_7]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+2) = 11+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder16N2_11]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+3) = 15+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder16N2_15]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1267387106 0 0 0 0 0 0 0)*b) SecondEncoder16N1_3Even SecondEncoder16N1_3Odd) SecondEncoder16N1_3Join
theorem SecondEncoder16N0_0Even : (word 1956512382 254568523 1862669656 768693989 1463437342 78298572 1829284247 708724488) + (word 150886027 0 0 0 0 0 0 0) * (word 483270713 339420321 1508752636 1143160421 1591751698 1685434957 411360902 554773908) = (word 435209719 1254180618 150070925 417971620 1828397618 1911383097 1520141951 1057785263) := by
  exact scalar_horner_cells 150886027 1956512382 254568523 1862669656 768693989 1463437342 78298572 1829284247 708724488 483270713 339420321 1508752636 1143160421 1591751698 1685434957 411360902 554773908 435209719 1254180618 150070925 417971620 1828397618 1911383097 1520141951 1057785263
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (72918799806539633) 435209719 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (51213783973323190) 1254180618 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (227649692834486828) 150070925 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (172486934917031356) 417971620 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (240173091145161188) 1828397618 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (254308584506944411) 1911383097 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (62068613995200601) 1520141951 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (83707631570108004) 1057785263 2147483647).mpr (by norm_num))
theorem SecondEncoder16N0_0Odd : (word 1950963138 1485647090 866375813 1933106204 929305081 1214497936 1670425920 656215171) + (word 150886027 0 0 0 0 0 0 0) * (word 384502279 384995459 552853411 879605544 690939307 1527380685 141362109 1330091401) = (word 131357719 1180985334 54116408 1135724401 261159701 1457214695 874561825 1790395621) := by
  exact scalar_horner_cells 150886027 1950963138 1485647090 866375813 1933106204 929305081 1214497936 1670425920 656215171 384502279 384995459 552853411 879605544 690939307 1527380685 141362109 1330091401 131357719 1180985334 54116408 1135724401 261159701 1457214695 874561825 1790395621
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (58016023201718671) 131357719 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (58090436707198483) 1180985334 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (83417855565563910) 54116408 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (132720187794439892) 1135724401 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (104253087860668370) 261159701 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (230460404490686431) 1457214695 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (21329568665776863) 874561825 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (200692207699968998) 1790395621 2147483647).mpr (by norm_num))
theorem SecondEncoder16N0_0Join : (word 435209719 1254180618 150070925 417971620 1828397618 1911383097 1520141951 1057785263) + (word 326035283 0 0 0 0 0 0 0) * (word 131357719 1180985334 54116408 1135724401 261159701 1457214695 874561825 1790395621) = (word 183873725 797039291 1907039922 374958336 1072660224 840444974 1184297528 1631332739) := by
  exact scalar_horner_cells 326035283 435209719 1254180618 150070925 417971620 1828397618 1911383097 1520141951 1057785263 131357719 1180985334 54116408 1135724401 261159701 1457214695 874561825 1790395621 183873725 797039291 1907039922 374958336 1072660224 840444974 1184297528 1631332739
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (42827251523609196) 183873725 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (385042888843720140) 797039291 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (17643858547294389) 1907039922 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (370286226908012103) 374958336 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (85147278852128001) 1072660224 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (475103407387466782) 840444974 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (285138013635013426) 1184297528 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (583732144032481006) 1631332739 2147483647).mpr (by norm_num))
theorem SecondEncoder16N0_0 : naturalEval (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) (word 150886027 0 0 0 0 0 0 0) = (word 183873725 797039291 1907039922 374958336 1072660224 840444974 1184297528 1631332739) := by
  rw [natural_eval_four (n := 16),SecondEncoder16Double0,SecondEncoder16Twice0]
  have hl0 : laneCoefficients 16 0 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+0) = 0+4*j.val
    omega
  rw [hl0]
  rw [SecondEncoder16N1_0]
  have hl1 : laneCoefficients 16 1 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+1) = 1+4*j.val
    omega
  rw [hl1]
  rw [SecondEncoder16N1_1]
  have hl2 : laneCoefficients 16 2 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+2) = 2+4*j.val
    omega
  rw [hl2]
  rw [SecondEncoder16N1_2]
  have hl3 : laneCoefficients 16 3 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+3) = 3+4*j.val
    omega
  rw [hl3]
  rw [SecondEncoder16N1_3]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 326035283 0 0 0 0 0 0 0)*b) SecondEncoder16N0_0Even SecondEncoder16N0_0Odd) SecondEncoder16N0_0Join
theorem SecondEncoder16Actual : ConcreteProjection.secondEncoder FinalMessageValues
    (parentIndex (pinnedQueries ⟨16,by omega⟩)) = Second16Value := by
  unfold ConcreteProjection.secondEncoder
  change naturalEval FinalMessageValues (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine16X ⟨63076,by omega⟩)) = _
  rw [SecondEncoder16X]
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (150886027:ZMod AspisCircleGroupOrder.P) = (word 150886027 0 0 0 0 0 0 0) from embedded_scalar_word 150886027,Second16Value]
  simpa only [Nat.one_mul,Nat.zero_add] using SecondEncoder16N0_0
#print axioms SecondEncoder16X
#print axioms SecondEncoder16Actual
end AspisRefine.PinnedArithmetic
