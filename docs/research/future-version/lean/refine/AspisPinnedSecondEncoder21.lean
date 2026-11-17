import AspisPinnedSecondEncoder20
import AspisPinnedNaturalEvalCells
import AspisPinnedScalarHornerCells
import R1NaturalEmbedding
import AspisPinnedFinalCoordinates
import AspisPinnedSecondValue21
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 AspisCircleTensorBinding AspisCircleGroupOrder
open AspisRefine.Pinned
attribute [local irreducible] naturalEval FinalMessageValues word
theorem CirclePower259432448 : (g^(259432448:Nat)).val = (1099235362,336369031) := by
  exact circle_power_even 129716224 968222885 1605753741 1099235362 336369031 CirclePower129716224 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1640989521697771856) 1099235362 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3109455039421125570) 336369031 2147483647).mpr (by norm_num))
theorem SecondEncoder21X : AspisV5FriReleasedLineGeometry.storedLine16X ⟨46968,by omega⟩ = (1099235362:ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine16X AspisV5FriReleasedLineGeometry.storedLine16Point AspisV5FriReleasedLineGeometry.line16Point
  change AspisCircleGroupOrder.X (g^(259432448:Int)) = _
  exact circle_nat_coordinate 259432448 1099235362 336369031 CirclePower259432448
theorem SecondEncoder21Double0 : doubledFactor ((word 1099235362 0 0 0 0 0 0 0)) 1 = (word 297485745 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1099235362 : ZMod AspisCircleGroupOrder.P) 1 = 297485745 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2416636762142542087) 297485745 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1099235362:ZMod AspisCircleGroupOrder.P) = (word 1099235362 0 0 0 0 0 0 0) from embedded_scalar_word 1099235362,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (297485745:ZMod AspisCircleGroupOrder.P) = (word 297485745 0 0 0 0 0 0 0) from embedded_scalar_word 297485745] at hm
  exact hm
theorem SecondEncoder21Double1 : doubledFactor ((word 297485745 0 0 0 0 0 0 0)) 1 = (word 1342663106 0 0 0 0 0 0 0) := by
  have h : doubledFactor (297485745 : ZMod AspisCircleGroupOrder.P) 1 = 1342663106 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (176995536956410049) 1342663106 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (297485745:ZMod AspisCircleGroupOrder.P) = (word 297485745 0 0 0 0 0 0 0) from embedded_scalar_word 297485745,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1342663106:ZMod AspisCircleGroupOrder.P) = (word 1342663106 0 0 0 0 0 0 0) from embedded_scalar_word 1342663106] at hm
  exact hm
theorem SecondEncoder21Double2 : doubledFactor ((word 1342663106 0 0 0 0 0 0 0)) 1 = (word 1286338376 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1342663106 : ZMod AspisCircleGroupOrder.P) 1 = 1286338376 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3605488432427134471) 1286338376 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1342663106:ZMod AspisCircleGroupOrder.P) = (word 1342663106 0 0 0 0 0 0 0) from embedded_scalar_word 1342663106,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1286338376:ZMod AspisCircleGroupOrder.P) = (word 1286338376 0 0 0 0 0 0 0) from embedded_scalar_word 1286338376] at hm
  exact hm
theorem SecondEncoder21Double3 : doubledFactor ((word 1286338376 0 0 0 0 0 0 0)) 1 = (word 1844593115 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1286338376 : ZMod AspisCircleGroupOrder.P) 1 = 1844593115 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3309332835140634751) 1844593115 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1286338376:ZMod AspisCircleGroupOrder.P) = (word 1286338376 0 0 0 0 0 0 0) from embedded_scalar_word 1286338376,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1844593115:ZMod AspisCircleGroupOrder.P) = (word 1844593115 0 0 0 0 0 0 0) from embedded_scalar_word 1844593115] at hm
  exact hm
theorem SecondEncoder21Double4 : doubledFactor ((word 1844593115 0 0 0 0 0 0 0)) 1 = (word 1591388166 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1844593115 : ZMod AspisCircleGroupOrder.P) 1 = 1591388166 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6805047519810806449) 1591388166 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1844593115:ZMod AspisCircleGroupOrder.P) = (word 1844593115 0 0 0 0 0 0 0) from embedded_scalar_word 1844593115,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1591388166:ZMod AspisCircleGroupOrder.P) = (word 1591388166 0 0 0 0 0 0 0) from embedded_scalar_word 1591388166] at hm
  exact hm
theorem SecondEncoder21Double5 : doubledFactor ((word 1591388166 0 0 0 0 0 0 0)) 1 = (word 227866852 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1591388166 : ZMod AspisCircleGroupOrder.P) 1 = 227866852 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5065032589769687111) 227866852 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1591388166:ZMod AspisCircleGroupOrder.P) = (word 1591388166 0 0 0 0 0 0 0) from embedded_scalar_word 1591388166,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (227866852:ZMod AspisCircleGroupOrder.P) = (word 227866852 0 0 0 0 0 0 0) from embedded_scalar_word 227866852] at hm
  exact hm
theorem SecondEncoder21Twice0 : doubledFactor (word 1099235362 0 0 0 0 0 0 0) 2 = (word 1342663106 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder21Double0,SecondEncoder21Double1]
theorem SecondEncoder21Twice2 : doubledFactor (word 1342663106 0 0 0 0 0 0 0) 2 = (word 1844593115 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder21Double2,SecondEncoder21Double3]
theorem SecondEncoder21Twice4 : doubledFactor (word 1844593115 0 0 0 0 0 0 0) 2 = (word 227866852 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder21Double4,SecondEncoder21Double5]
theorem SecondEncoder21N2_0Even : (word 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200) + (word 1844593115 0 0 0 0 0 0 0) * (word 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909) = (word 1144889027 210214375 167371357 2106594362 747899439 666362661 1689971546 121323538) := by
  exact scalar_horner_cells 1844593115 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909 1144889027 210214375 167371357 2106594362 747899439 666362661 1689971546 121323538
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1386384895693210452) 1144889027 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1490561744541092322) 210214375 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2923433649197392776) 167371357 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (66055740094855562) 2106594362 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2511405018366570257) 747899439 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1961030306308419020) 666362661 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (398407133590982912) 1689971546 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3396072839688270735) 121323538 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_0Odd : (word 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927) + (word 1844593115 0 0 0 0 0 0 0) * (word 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409) = (word 2106974016 520310905 470331649 1702496585 1791201727 171789093 116631805 1687519336) := by
  exact scalar_horner_cells 1844593115 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409 2106974016 520310905 470331649 1702496585 1791201727 171789093 116631805 1687519336
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2403275225927095061) 2106974016 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1724201559701069851) 520310905 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1289085597838815222) 470331649 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2115041941812265576) 1702496585 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1101800767166008788) 1791201727 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3282930447593417586) 171789093 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3176531474019584997) 116631805 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2033253319851793962) 1687519336 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_0Join : (word 1144889027 210214375 167371357 2106594362 747899439 666362661 1689971546 121323538) + (word 1591388166 0 0 0 0 0 0 0) * (word 2106974016 520310905 470331649 1702496585 1791201727 171789093 116631805 1687519336) = (word 164852306 2138067504 334951930 1977691087 311610604 965766919 1206892926 1377443702) := by
  exact scalar_horner_cells 1591388166 1144889027 210214375 167371357 2106594362 747899439 666362661 1689971546 121323538 2106974016 520310905 470331649 1702496585 1791201727 171789093 116631805 1687519336 164852306 2138067504 334951930 1977691087 311610604 965766919 1206892926 1377443702
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3353013516276783683) 164852306 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (828016617067964605) 2138067504 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (748480220481237091) 334951930 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2709332920131007472) 1977691087 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2850497232014462121) 311610604 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (273383130314436099) 965766919 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (185606475946191176) 1206892926 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2685498301327901314) 1377443702 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_0 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) (word 1844593115 0 0 0 0 0 0 0) = (word 164852306 2138067504 334951930 1977691087 311610604 965766919 1206892926 1377443702) := by
  rw [natural_eval_four (n := 1),SecondEncoder21Double4,SecondEncoder21Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1591388166 0 0 0 0 0 0 0)*b) SecondEncoder21N2_0Even SecondEncoder21N2_0Odd) SecondEncoder21N2_0Join
theorem SecondEncoder21N2_4Even : (word 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626) + (word 1844593115 0 0 0 0 0 0 0) * (word 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860) = (word 1715910741 279020377 1071008272 2139068687 41687059 1198134418 961840108 1094096355) := by
  exact scalar_horner_cells 1844593115 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860 1715910741 279020377 1071008272 2139068687 41687059 1198134418 961840108 1094096355
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2632658796517035489) 1715910741 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3041223586908492254) 279020377 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4513099016452297) 1071008272 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2798269147351659298) 2139068687 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3690199834206119341) 41687059 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1159194899853967701) 1198134418 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1719213406602183924) 961840108 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (383839280391208526) 1094096355 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_4Odd : (word 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811) + (word 1844593115 0 0 0 0 0 0 0) * (word 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635) = (word 527871872 742959112 1298110488 1164950048 1183543254 2114827535 1782258278 309568208) := by
  exact scalar_horner_cells 1844593115 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635 527871872 742959112 1298110488 1164950048 1183543254 2114827535 1782258278 309568208
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2322025906413220603) 527871872 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3578435440068679650) 742959112 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3413157181378504537) 1298110488 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2464388421985579443) 1164950048 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (135248398865035375) 1183543254 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3308676779156710671) 2114827535 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1474260640130390507) 1782258278 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (923435844173445836) 309568208 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_4Join : (word 1715910741 279020377 1071008272 2139068687 41687059 1198134418 961840108 1094096355) + (word 1591388166 0 0 0 0 0 0 0) * (word 527871872 742959112 1298110488 1164950048 1183543254 2114827535 1782258278 309568208) = (word 277593512 1882961102 1504311986 1693949934 799543117 1220382900 1033826767 630282110) := by
  exact scalar_horner_cells 1591388166 1715910741 279020377 1071008272 2139068687 41687059 1198134418 961840108 1094096355 527871872 742959112 1298110488 1164950048 1183543254 2114827535 1782258278 309568208 277593512 1882961102 1504311986 1693949934 799543117 1220382900 1033826767 630282110
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (840049051980977493) 277593512 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1182336338937688969) 1882961102 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2065797669834693280) 1504311986 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1853887722507400655) 1693949934 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1883476728406419223) 799543117 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3365511513528085228) 1220382900 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2836264733326578256) 1033826767 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (492643183875122883) 630282110 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_4 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) (word 1844593115 0 0 0 0 0 0 0) = (word 277593512 1882961102 1504311986 1693949934 799543117 1220382900 1033826767 630282110) := by
  rw [natural_eval_four (n := 1),SecondEncoder21Double4,SecondEncoder21Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1591388166 0 0 0 0 0 0 0)*b) SecondEncoder21N2_4Even SecondEncoder21N2_4Odd) SecondEncoder21N2_4Join
theorem SecondEncoder21N2_8Even : (word 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522) + (word 1844593115 0 0 0 0 0 0 0) * (word 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864) = (word 1030200875 586626614 2090437234 1135713035 292560645 818718414 519142332 1760119491) := by
  exact scalar_horner_cells 1844593115 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864 1030200875 586626614 2090437234 1135713035 292560645 818718414 519142332 1760119491
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3748251916662910886) 1030200875 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2188618415524553857) 586626614 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (680173947156208959) 2090437234 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (641890961384845872) 1135713035 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2321145772890088308) 292560645 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2082747506319284009) 818718414 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (220371057227573022) 519142332 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1967581111778068882) 1760119491 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_8Odd : (word 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772) + (word 1844593115 0 0 0 0 0 0 0) * (word 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549) = (word 232364010 1347404292 343396265 129915548 1091156263 1809797698 1248288823 387362537) := by
  exact scalar_horner_cells 1844593115 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549 232364010 1347404292 343396265 129915548 1091156263 1809797698 1248288823 387362537
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1385087494682834032) 232364010 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3793981153166354048) 1347404292 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2163051059095693492) 343396265 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (472631992301656582) 129915548 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2742052091759314292) 1091156263 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2074857802715140583) 1809797698 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (203054883698677129) 1248288823 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (544060064617260907) 387362537 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_8Join : (word 1030200875 586626614 2090437234 1135713035 292560645 818718414 519142332 1760119491) + (word 1591388166 0 0 0 0 0 0 0) * (word 232364010 1347404292 343396265 129915548 1091156263 1809797698 1248288823 387362537) = (word 800731644 1192502796 180634581 1412636570 647252951 1579690677 209377642 1740662173) := by
  exact scalar_horner_cells 1591388166 1030200875 586626614 2090437234 1135713035 292560645 818718414 519142332 1760119491 232364010 1347404292 343396265 129915548 1091156263 1809797698 1248288823 387362537 800731644 1192502796 180634581 1412636570 647252951 1579690677 209377642 1740662173
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (369781336748506535) 800731644 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2144243245693035086) 1192502796 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (546476754460037224) 180634581 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (206746066802318003) 1412636570 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1736453164487544303) 647252951 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2880090640269960282) 1579690677 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1986512061191410950) 209377642 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (616444159093656633) 1740662173 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_8 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) (word 1844593115 0 0 0 0 0 0 0) = (word 800731644 1192502796 180634581 1412636570 647252951 1579690677 209377642 1740662173) := by
  rw [natural_eval_four (n := 1),SecondEncoder21Double4,SecondEncoder21Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1591388166 0 0 0 0 0 0 0)*b) SecondEncoder21N2_8Even SecondEncoder21N2_8Odd) SecondEncoder21N2_8Join
theorem SecondEncoder21N2_12Even : (word 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325) + (word 1844593115 0 0 0 0 0 0 0) * (word 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738) = (word 1810954072 1887564654 73319422 1529291290 1301013222 1870211328 1995548931 2124810727) := by
  exact scalar_horner_cells 1844593115 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738 1810954072 1887564654 73319422 1529291290 1301013222 1870211328 1995548931 2124810727
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1421975559452834015) 1810954072 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1455572475182808198) 1887564654 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2203068463104722381) 73319422 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (245352842877455330) 1529291290 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3023880035403427112) 1301013222 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (331151068388405432) 1870211328 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3484935072777745675) 1995548931 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3284836180221878195) 2124810727 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_12Odd : (word 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223) + (word 1844593115 0 0 0 0 0 0 0) * (word 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288) = (word 921321763 1346537710 1677600980 921814240 474404002 1911185060 2072717563 729906640) := by
  exact scalar_horner_cells 1844593115 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288 921321763 1346537710 1677600980 921814240 474404002 1911185060 2072717563 729906640
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1933549140868829117) 921321763 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1045723178354882957) 1346537710 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (778430899223204678) 1677600980 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1582009774412196316) 921814240 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (746198388249249196) 474404002 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2998713559190289012) 1911185060 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2546854700483521349) 2072717563 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3567971171003107343) 729906640 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_12Join : (word 1810954072 1887564654 73319422 1529291290 1301013222 1870211328 1995548931 2124810727) + (word 1591388166 0 0 0 0 0 0 0) * (word 921321763 1346537710 1677600980 921814240 474404002 1911185060 2072717563 729906640) = (word 1789742349 907235390 230706962 1568417746 363298970 220575500 442799149 563930835) := by
  exact scalar_horner_cells 1591388166 1810954072 1887564654 73319422 1529291290 1301013222 1870211328 1995548931 2124810727 921321763 1346537710 1677600980 921814240 474404002 1911185060 2072717563 729906640 1789742349 907235390 230706962 1568417746 363298970 220575500 442799149 563930835
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1466180552527410730) 1789742349 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2142864178654304514) 907235390 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2669714346915322102) 230706962 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1466964274315575130) 1568417746 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (754960915986853554) 363298970 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3041437289390211288) 220575500 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3298498203214108389) 442799149 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1161564791305632967) 563930835 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_12 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) (word 1844593115 0 0 0 0 0 0 0) = (word 1789742349 907235390 230706962 1568417746 363298970 220575500 442799149 563930835) := by
  rw [natural_eval_four (n := 1),SecondEncoder21Double4,SecondEncoder21Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1591388166 0 0 0 0 0 0 0)*b) SecondEncoder21N2_12Even SecondEncoder21N2_12Odd) SecondEncoder21N2_12Join
theorem SecondEncoder21N1_0Even : (word 164852306 2138067504 334951930 1977691087 311610604 965766919 1206892926 1377443702) + (word 1342663106 0 0 0 0 0 0 0) * (word 277593512 1882961102 1504311986 1693949934 799543117 1220382900 1033826767 630282110) = (word 510877563 564503885 1904697582 147036440 924567143 2079890519 515950617 1125129886) := by
  exact scalar_horner_cells 1342663106 164852306 2138067504 334951930 1977691087 311610604 965766919 1206892926 1377443702 277593512 1882961102 1504311986 1693949934 799543117 1220382900 1033826767 630282110 510877563 564503885 1904697582 147036440 924567143 2079890519 515950617 1125129886
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (372714567192220578) 510877563 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2528182403826570316) 564503885 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2019784203850740446) 1904697582 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2274404081770626091) 147036440 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1073517045163752006) 924567143 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1638563095989054319) 2079890519 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1388081059253051228) 515950617 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (846256536846277362) 1125129886 2147483647).mpr (by norm_num))
theorem SecondEncoder21N1_0Odd : (word 800731644 1192502796 180634581 1412636570 647252951 1579690677 209377642 1740662173) + (word 1342663106 0 0 0 0 0 0 0) * (word 1789742349 907235390 230706962 1568417746 363298970 220575500 442799149 563930835) = (word 162949277 1629591275 688230085 164589994 1963121656 375202594 2067070062 270327586) := by
  exact scalar_horner_cells 1342663106 800731644 1192502796 180634581 1412636570 647252951 1579690677 209377642 1740662173 1789742349 907235390 230706962 1568417746 363298970 220575500 442799149 563930835 162949277 1629591275 688230085 164589994 1963121656 375202594 2067070062 270327586
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2403021022048807638) 162949277 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1218111487803024136) 1629591275 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (309761726355378553) 688230085 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2105856643762515646) 164589994 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (487788124114053771) 1963121656 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (296158587517193677) 375202594 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (594530080939874436) 2067070062 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (757169128230935683) 270327586 2147483647).mpr (by norm_num))
theorem SecondEncoder21N1_0Join : (word 510877563 564503885 1904697582 147036440 924567143 2079890519 515950617 1125129886) + (word 1286338376 0 0 0 0 0 0 0) * (word 162949277 1629591275 688230085 164589994 1963121656 375202594 2067070062 270327586) = (word 1533059379 685524102 1241580744 1546973306 920965794 1076601957 1954342329 1406498909) := by
  exact scalar_horner_cells 1286338376 510877563 564503885 1904697582 147036440 924567143 2079890519 515950617 1125129886 162949277 1629591275 688230085 164589994 1963121656 375202594 2067070062 270327586 1533059379 685524102 1241580744 1546973306 920965794 1076601957 1954342329 1406498909
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (209607908857431715) 1533059379 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2096205794791773285) 685524102 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (885296771757939542) 1241580744 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (211718425734846184) 1546973306 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2525238723794037799) 920965794 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (482637497516837863) 1076601957 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2658951547147249929) 1954342329 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (347732749088370222) 1406498909 2147483647).mpr (by norm_num))
theorem SecondEncoder21N1_0 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) (word 1342663106 0 0 0 0 0 0 0) = (word 1533059379 685524102 1241580744 1546973306 920965794 1076601957 1954342329 1406498909) := by
  rw [natural_eval_four (n := 4),SecondEncoder21Double2,SecondEncoder21Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+0) = 0+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder21N2_0]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+1) = 4+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder21N2_4]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+2) = 8+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder21N2_8]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+3) = 12+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder21N2_12]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1286338376 0 0 0 0 0 0 0)*b) SecondEncoder21N1_0Even SecondEncoder21N1_0Odd) SecondEncoder21N1_0Join
theorem SecondEncoder21N2_1Even : (word 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410) + (word 1844593115 0 0 0 0 0 0 0) * (word 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958) = (word 766027586 952111907 1028126049 10765192 2135485900 437287903 1118616030 446248509) := by
  exact scalar_horner_cells 1844593115 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958 766027586 952111907 1028126049 10765192 2135485900 437287903 1118616030 446248509
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2287823658307596356) 766027586 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1241480704819909348) 952111907 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2113632326429553299) 1028126049 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1921161986130941500) 10765192 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1380786969456793839) 2135485900 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2355663606985424059) 437287903 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1508841768350368430) 1118616030 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (633479314494722580) 446248509 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_1Odd : (word 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642) + (word 1844593115 0 0 0 0 0 0 0) * (word 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752) = (word 632164472 212889598 777137890 1785781243 1960586557 285882861 1496368036 731968877) := by
  exact scalar_horner_cells 1844593115 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752 632164472 212889598 777137890 1785781243 1960586557 285882861 1496368036 731968877
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1082637446574863981) 632164472 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2541288412420734796) 212889598 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (599754005419961524) 777137890 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3623929935860287956) 1785781243 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2769298385889337554) 1960586557 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2508857552543398047) 285882861 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1731493480986952537) 1496368036 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3184307725521590122) 731968877 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_1Join : (word 766027586 952111907 1028126049 10765192 2135485900 437287903 1118616030 446248509) + (word 1591388166 0 0 0 0 0 0 0) * (word 632164472 212889598 777137890 1785781243 1960586557 285882861 1496368036 731968877) = (word 2091383828 2048172668 1287707105 1548015846 2091734743 482606528 1844779908 1721055854) := by
  exact scalar_horner_cells 1591388166 766027586 952111907 1028126049 10765192 2135485900 437287903 1118616030 446248509 632164472 212889598 777137890 1785781243 1960586557 285882861 1496368036 731968877 2091383828 2048172668 1287707105 1548015846 2091734743 482606528 1844779908 1721055854
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1006019060472465938) 2091383828 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (338789987873809175) 2048172668 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1236728042524335789) 1287707105 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2841871137185735530) 1548015846 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3120054247363970362) 2091734743 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (454950602294910829) 482606528 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2381302385589678006) 1844779908 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1164846609184358091) 1721055854 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_1 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) (word 1844593115 0 0 0 0 0 0 0) = (word 2091383828 2048172668 1287707105 1548015846 2091734743 482606528 1844779908 1721055854) := by
  rw [natural_eval_four (n := 1),SecondEncoder21Double4,SecondEncoder21Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1591388166 0 0 0 0 0 0 0)*b) SecondEncoder21N2_1Even SecondEncoder21N2_1Odd) SecondEncoder21N2_1Join
theorem SecondEncoder21N2_5Even : (word 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055) + (word 1844593115 0 0 0 0 0 0 0) * (word 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331) = (word 1798178889 642006281 182327022 61023997 1926771420 1442244067 1693207093 905157565) := by
  exact scalar_horner_cells 1844593115 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331 1798178889 642006281 182327022 61023997 1926771420 1442244067 1693207093 905157565
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2519354793424646301) 1798178889 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (935582669143311891) 642006281 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1354911503249235267) 182327022 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2329441886386485473) 61023997 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2087237210685930622) 1926771420 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (124182130275420137) 1442244067 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2864139529138035393) 1693207093 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3206787004690990120) 905157565 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_5Odd : (word 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285) + (word 1844593115 0 0 0 0 0 0 0) * (word 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097) = (word 1992035638 1316828846 1038081621 1559538854 641738617 2044600310 585545411 332662292) := by
  exact scalar_horner_cells 1844593115 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097 1992035638 1316828846 1038081621 1559538854 641738617 2044600310 585545411 332662292
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2916197290409146686) 1992035638 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1562648156735139390) 1316828846 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1721914859501972851) 1038081621 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3072946682626446130) 1559538854 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (354491643864897262) 641738617 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (912954010439725643) 2044600310 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1962040871229690677) 585545411 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3940283492125286440) 332662292 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_5Join : (word 1798178889 642006281 182327022 61023997 1926771420 1442244067 1693207093 905157565) + (word 1591388166 0 0 0 0 0 0 0) * (word 1992035638 1316828846 1038081621 1559538854 641738617 2044600310 585545411 332662292) = (word 138065253 1466678670 541142706 15375463 430111785 1542480744 1949276094 1688368077) := by
  exact scalar_horner_cells 1591388166 1798178889 642006281 182327022 61023997 1926771420 1442244067 1693207093 905157565 1992035638 1316828846 1038081621 1559538854 641738617 2044600310 585545411 332662292 138065253 1466678670 541142706 15375463 430111785 1542480744 1949276094 1688368077
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3170101942361638797) 138065253 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2095585842813842717) 1466678670 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1651990807183824108) 541142706 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2481831676733825761) 15375463 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1021255242685777842) 430111785 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3253752738976175527) 1542480744 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (931830039414213319) 1949276094 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (529394835668394037) 1688368077 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_5 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) (word 1844593115 0 0 0 0 0 0 0) = (word 138065253 1466678670 541142706 15375463 430111785 1542480744 1949276094 1688368077) := by
  rw [natural_eval_four (n := 1),SecondEncoder21Double4,SecondEncoder21Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1591388166 0 0 0 0 0 0 0)*b) SecondEncoder21N2_5Even SecondEncoder21N2_5Odd) SecondEncoder21N2_5Join
theorem SecondEncoder21N2_9Even : (word 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041) + (word 1844593115 0 0 0 0 0 0 0) * (word 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747) = (word 957469952 2132414382 778188951 241161198 1933437157 467383202 1850364281 400378829) := by
  exact scalar_horner_cells 1844593115 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747 957469952 2132414382 778188951 241161198 1933437157 467383202 1850364281 400378829
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1695814175671998716) 957469952 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (921596683018942741) 2132414382 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3571874894742193665) 778188951 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1246826061489281161) 241161198 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1993540963723178754) 1933437157 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1057945730976484239) 467383202 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2404824723168625353) 1850364281 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2899281188615399946) 400378829 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_9Odd : (word 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742) + (word 1844593115 0 0 0 0 0 0 0) * (word 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285) = (word 44741871 9650597 305845267 1541131368 1679802966 598712290 182805451 118009094) := by
  exact scalar_horner_cells 1844593115 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285 44741871 9650597 305845267 1541131368 1679802966 598712290 182805451 118009094
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3454063266824461427) 44741871 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3146384475705760159) 9650597 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (612833664270098978) 305845267 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (480893971040753503) 1541131368 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3652130959442169554) 1679802966 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2372558848840275066) 598712290 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3762631803470760041) 182805451 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3297492942171837517) 118009094 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_9Join : (word 957469952 2132414382 778188951 241161198 1933437157 467383202 1850364281 400378829) + (word 1591388166 0 0 0 0 0 0 0) * (word 44741871 9650597 305845267 1541131368 1679802966 598712290 182805451 118009094) = (word 659477942 579928399 1453326566 2018325351 2129871654 1875620428 1176040064 66039044) := by
  exact scalar_horner_cells 1591388166 957469952 2132414382 778188951 241161198 1933437157 467383202 1850364281 400378829 44741871 9650597 305845267 1541131368 1679802966 598712290 182805451 118009094 659477942 579928399 1453326566 2018325351 2129871654 1875620428 1176040064 66039044
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (71201684991568538) 659477942 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (15357847993049484) 579928399 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (486718539309099273) 1453326566 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2452538221527752286) 2018325351 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2673218563237537513) 2129871654 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (952783653612143342) 1875620428 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (290914433252057147) 1176040064 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (187798276072360433) 66039044 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_9 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) (word 1844593115 0 0 0 0 0 0 0) = (word 659477942 579928399 1453326566 2018325351 2129871654 1875620428 1176040064 66039044) := by
  rw [natural_eval_four (n := 1),SecondEncoder21Double4,SecondEncoder21Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1591388166 0 0 0 0 0 0 0)*b) SecondEncoder21N2_9Even SecondEncoder21N2_9Odd) SecondEncoder21N2_9Join
theorem SecondEncoder21N2_13Even : (word 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509) + (word 1844593115 0 0 0 0 0 0 0) * (word 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963) = (word 1022486720 1356775910 267850361 1626874025 706532850 1566219339 2075810407 163664054) := by
  exact scalar_horner_cells 1844593115 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963 1022486720 1356775910 267850361 1626874025 706532850 1566219339 2075810407 163664054
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3612052761391184653) 1022486720 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3383815345716546980) 1356775910 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3072307998223303367) 267850361 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3494938755611432985) 1626874025 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3497922457732815375) 706532850 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1222099706322031073) 1566219339 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (598419023509476491) 2075810407 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2997087448465521254) 163664054 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_13Odd : (word 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964) + (word 1844593115 0 0 0 0 0 0 0) * (word 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140) = (word 596663887 1546908696 941988347 808145263 705113283 102454573 469670149 1320267780) := by
  exact scalar_horner_cells 1844593115 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140 596663887 1546908696 941988347 808145263 705113283 102454573 469670149 1320267780
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (700844755665064224) 596663887 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1043053995968469998) 1546908696 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2188572579988954022) 941988347 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2054645861721583202) 808145263 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3776750222629388320) 705113283 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2186755771476836249) 102454573 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (440555035848623124) 469670149 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2081850474984194064) 1320267780 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_13Join : (word 1022486720 1356775910 267850361 1626874025 706532850 1566219339 2075810407 163664054) + (word 1591388166 0 0 0 0 0 0 0) * (word 596663887 1546908696 941988347 808145263 705113283 102454573 469670149 1320267780) = (word 1004059756 50979645 20901166 765786643 853207751 79471736 1897792321 321321982) := by
  exact scalar_horner_cells 1591388166 1022486720 1356775910 267850361 1626874025 706532850 1566219339 2075810407 163664054 596663887 1546908696 941988347 808145263 705113283 102454573 469670149 1320267780 1004059756 50979645 20901166 765786643 853207751 79471736 1897792321 321321982
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (949523849873847962) 1004059756 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2461732194053667446) 50979645 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1499069108193551963) 20901166 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1286072809574031683) 765786643 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1122108934962141828) 853207751 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (163044996591002457) 79471736 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (747427519117867141) 1897792321 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2101058521206755534) 321321982 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_13 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) (word 1844593115 0 0 0 0 0 0 0) = (word 1004059756 50979645 20901166 765786643 853207751 79471736 1897792321 321321982) := by
  rw [natural_eval_four (n := 1),SecondEncoder21Double4,SecondEncoder21Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1591388166 0 0 0 0 0 0 0)*b) SecondEncoder21N2_13Even SecondEncoder21N2_13Odd) SecondEncoder21N2_13Join
theorem SecondEncoder21N1_1Even : (word 2091383828 2048172668 1287707105 1548015846 2091734743 482606528 1844779908 1721055854) + (word 1342663106 0 0 0 0 0 0 0) * (word 138065253 1466678670 541142706 15375463 430111785 1542480744 1949276094 1688368077) = (word 1484000000 805563569 1968560683 1067011403 147036316 1393069005 1310294257 1152806193) := by
  exact scalar_horner_cells 1342663106 2091383828 2048172668 1287707105 1548015846 2091734743 482606528 1844779908 1721055854 138065253 1466678670 541142706 15375463 430111785 1542480744 1949276094 1688368077 1484000000 805563569 1968560683 1067011403 147036316 1393069005 1310294257 1152806193
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (185375123515039646) 1484000000 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1969255340614321688) 805563569 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (726572347714911941) 1968560683 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (20644068455783924) 1067011403 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (577495227267038953) 147036316 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2071031987166837392) 1393069005 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2617221096666367872) 1310294257 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2266909528057123016) 1152806193 2147483647).mpr (by norm_num))
theorem SecondEncoder21N1_1Odd : (word 659477942 579928399 1453326566 2018325351 2129871654 1875620428 1176040064 66039044) + (word 1342663106 0 0 0 0 0 0 0) * (word 1004059756 50979645 20901166 765786643 853207751 79471736 1897792321 321321982) = (word 1932843166 1188337052 1956708983 485704150 241275311 1752414786 2074960357 1421953779) := by
  exact scalar_horner_cells 1342663106 659477942 579928399 1453326566 2018325351 2129871654 1875620428 1176040064 66039044 1004059756 50979645 20901166 765786643 853207751 79471736 1897792321 321321982 1932843166 1188337052 1956708983 485704150 241275311 1752414786 2074960357 1421953779
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1348113991260040078) 1932843166 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (68448489078405769) 1188337052 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (28063225913908162) 1956708983 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1028193474642018509) 485704150 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1145570571150806260) 241275311 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (106703769772592444) 1752414786 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2548095733432849090) 2074960357 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (431427170444235136) 1421953779 2147483647).mpr (by norm_num))
theorem SecondEncoder21N1_1Join : (word 1484000000 805563569 1968560683 1067011403 147036316 1393069005 1310294257 1152806193) + (word 1286338376 0 0 0 0 0 0 0) * (word 1932843166 1188337052 1956708983 485704150 241275311 1752414786 2074960357 1421953779) = (word 450728249 566814268 1532536452 735223674 71740277 485599066 173872905 24746241) := by
  exact scalar_horner_cells 1286338376 1484000000 805563569 1968560683 1067011403 147036316 1393069005 1310294257 1152806193 1932843166 1188337052 1956708983 485704150 241275311 1752414786 2074960357 1421953779 450728249 566814268 1532536452 735223674 71740277 485599066 173872905 24746241
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2486290340699138416) 450728249 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1528603554415871121) 566814268 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2516989857465392291) 1532536452 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (624779888594471803) 735223674 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (310361691867671252) 71740277 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2254198391294696541) 485599066 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2669101137198054489) 173872905 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1829113715978729097) 24746241 2147483647).mpr (by norm_num))
theorem SecondEncoder21N1_1 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) (word 1342663106 0 0 0 0 0 0 0) = (word 450728249 566814268 1532536452 735223674 71740277 485599066 173872905 24746241) := by
  rw [natural_eval_four (n := 4),SecondEncoder21Double2,SecondEncoder21Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+0) = 1+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder21N2_1]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+1) = 5+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder21N2_5]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+2) = 9+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder21N2_9]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+3) = 13+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder21N2_13]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1286338376 0 0 0 0 0 0 0)*b) SecondEncoder21N1_1Even SecondEncoder21N1_1Odd) SecondEncoder21N1_1Join
theorem SecondEncoder21N2_2Even : (word 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473) + (word 1844593115 0 0 0 0 0 0 0) * (word 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432) = (word 1798098448 2020692906 1269664666 1682484726 1161026062 1531520406 1818865755 1611299628) := by
  exact scalar_horner_cells 1844593115 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432 1798098448 2020692906 1269664666 1682484726 1161026062 1531520406 1818865755 1611299628
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2235042690299584280) 1798098448 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3702279558401035361) 2020692906 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3672161428065830112) 1269664666 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3272620287773069398) 1682484726 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (324520110623686506) 1161026062 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2374841762328797590) 1531520406 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1183548140273275605) 1818865755 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1958372104750459153) 1611299628 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_2Odd : (word 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874) + (word 1844593115 0 0 0 0 0 0 0) * (word 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147) = (word 962383807 1345200450 2142438668 1787071402 1577467919 1679959683 1417458873 982901814) := by
  exact scalar_horner_cells 1844593115 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147 962383807 1345200450 2142438668 1787071402 1577467919 1679959683 1417458873 982901814
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3190466595034967761) 962383807 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3644887765201691913) 1345200450 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (861525741446726363) 2142438668 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3431833922307352096) 1787071402 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1314655525669506967) 1577467919 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1674012995424588445) 1679959683 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1184270871198299279) 1417458873 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2377514784067723779) 982901814 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_2Join : (word 1798098448 2020692906 1269664666 1682484726 1161026062 1531520406 1818865755 1611299628) + (word 1591388166 0 0 0 0 0 0 0) * (word 962383807 1345200450 2142438668 1787071402 1577467919 1679959683 1417458873 982901814) = (word 1624713849 1761100660 1476994589 146722837 1742104453 1293821580 1343569077 1924623416) := by
  exact scalar_horner_cells 1591388166 1798098448 2020692906 1269664666 1682484726 1161026062 1531520406 1818865755 1611299628 962383807 1345200450 2142438668 1787071402 1577467919 1679959683 1417458873 982901814 1624713849 1761100660 1476994589 146722837 1742104453 1293821580 1343569077 1924623416
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1531526203407926410) 1624713849 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2140736079048567606) 1761100660 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3409451543905667554) 1476994589 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2843924282622313458) 146722837 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2510363779702272616) 1742104453 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2673467960414831784) 1293821580 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2255727278102762673) 1343569077 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1564178316750832752) 1924623416 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_2 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) (word 1844593115 0 0 0 0 0 0 0) = (word 1624713849 1761100660 1476994589 146722837 1742104453 1293821580 1343569077 1924623416) := by
  rw [natural_eval_four (n := 1),SecondEncoder21Double4,SecondEncoder21Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1591388166 0 0 0 0 0 0 0)*b) SecondEncoder21N2_2Even SecondEncoder21N2_2Odd) SecondEncoder21N2_2Join
theorem SecondEncoder21N2_6Even : (word 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071) + (word 1844593115 0 0 0 0 0 0 0) * (word 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243) = (word 401089654 175937576 559442875 888659219 302521731 1139006737 1829142036 1473072858) := by
  exact scalar_horner_cells 1844593115 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243 401089654 175937576 559442875 888659219 302521731 1139006737 1829142036 1473072858
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2583158466062693013) 401089654 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (779681815535853362) 175937576 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3224674540249922281) 559442875 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (190463308395874902) 888659219 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (197487323092148778) 302521731 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2175904200490164834) 1139006737 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2035068439743854119) 1829142036 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1483866778703351016) 1473072858 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_6Odd : (word 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363) + (word 1844593115 0 0 0 0 0 0 0) * (word 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641) = (word 255770392 157608027 1245114265 1091881385 1553448515 1321159577 580156604 625980551) := by
  exact scalar_horner_cells 1844593115 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641 255770392 157608027 1245114265 1091881385 1553448515 1321159577 580156604 625980551
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3738280552315005537) 255770392 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2489693331039883921) 157608027 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1192211024307012705) 1245114265 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (353211905122701555) 1091881385 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2485253768625320958) 1553448515 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3685250025265693914) 1321159577 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3919813504303401345) 580156604 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2841984242079904078) 625980551 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_6Join : (word 401089654 175937576 559442875 888659219 302521731 1139006737 1829142036 1473072858) + (word 1591388166 0 0 0 0 0 0 0) * (word 255770392 157608027 1245114265 1091881385 1553448515 1321159577 580156604 625980551) = (word 914652732 1237969181 1495765057 1475342327 907945674 1856047959 135587936 1858103121) := by
  exact scalar_horner_cells 1591388166 401089654 175937576 559442875 888659219 302521731 1139006737 1829142036 1473072858 255770392 157608027 1245114265 1091881385 1553448515 1321159577 580156604 625980551 914652732 1237969181 1495765057 1475342327 907945674 1856047959 135587936 1858103121
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (407029975443070726) 914652732 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (250815549210346058) 1237969181 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1981460107198230865) 1495765057 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1737607115653349129) 1475342327 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2472139583563795221) 907945674 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2102477717374372519) 1856047959 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (923254355861490300) 135587936 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (996178042480632324) 1858103121 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_6 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) (word 1844593115 0 0 0 0 0 0 0) = (word 914652732 1237969181 1495765057 1475342327 907945674 1856047959 135587936 1858103121) := by
  rw [natural_eval_four (n := 1),SecondEncoder21Double4,SecondEncoder21Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1591388166 0 0 0 0 0 0 0)*b) SecondEncoder21N2_6Even SecondEncoder21N2_6Odd) SecondEncoder21N2_6Join
theorem SecondEncoder21N2_10Even : (word 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547) + (word 1844593115 0 0 0 0 0 0 0) * (word 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058) = (word 49603187 966990903 153768867 352613958 1407425077 748497828 1108922312 1524566664) := by
  exact scalar_horner_cells 1844593115 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058 49603187 966990903 153768867 352613958 1407425077 748497828 1108922312 1524566664
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1987642554405475764) 49603187 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3440966873085219311) 966990903 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2983981503934356710) 153768867 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (349311771285287901) 352613958 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2541327179990065919) 1407425077 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2469372954452113511) 748497828 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (419458296726184342) 1108922312 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2663387816287963217) 1524566664 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_10Odd : (word 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010) + (word 1844593115 0 0 0 0 0 0 0) * (word 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762) = (word 2107561490 712801030 1741200676 274848456 673859945 574918933 2081072559 983550732) := by
  exact scalar_horner_cells 1844593115 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762 2107561490 712801030 1741200676 274848456 673859945 574918933 2081072559 983550732
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1701229245816561690) 2107561490 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2444070769511518257) 712801030 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2305473569679424806) 1741200676 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1668098461130902875) 274848456 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3899221857084155435) 673859945 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2398082774292834797) 574918933 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (184490835443434192) 2081072559 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3742667924410632640) 983550732 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_10Join : (word 49603187 966990903 153768867 352613958 1407425077 748497828 1108922312 1524566664) + (word 1591388166 0 0 0 0 0 0 0) * (word 2107561490 712801030 1741200676 274848456 673859945 574918933 2081072559 983550732) = (word 1972695935 2145512570 1955479497 2035724234 876340563 1421164144 1543848069 327625480) := by
  exact scalar_horner_cells 1591388166 49603187 966990903 153768867 352613958 1407425077 748497828 1108922312 1524566664 2107561490 712801030 1741200676 274848456 673859945 574918933 2081072559 983550732 1972695935 2145512570 1955479497 2035724234 876340563 1421164144 1543848069 327625480
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3353948414352930527) 1972695935 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1134343124821601883) 2145512570 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2770926150571369083) 1955479497 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (437390580674385654) 2035724234 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1072372743421835947) 876340563 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (914919187134044706) 1421164144 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3311794244088859106) 1543848069 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1565210997090004176) 327625480 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_10 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) (word 1844593115 0 0 0 0 0 0 0) = (word 1972695935 2145512570 1955479497 2035724234 876340563 1421164144 1543848069 327625480) := by
  rw [natural_eval_four (n := 1),SecondEncoder21Double4,SecondEncoder21Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1591388166 0 0 0 0 0 0 0)*b) SecondEncoder21N2_10Even SecondEncoder21N2_10Odd) SecondEncoder21N2_10Join
theorem SecondEncoder21N2_14Even : (word 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597) + (word 1844593115 0 0 0 0 0 0 0) * (word 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208) = (word 959267582 1581165832 1040691195 707454566 1940409159 1496941637 802155678 70043094) := by
  exact scalar_horner_cells 1844593115 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208 959267582 1581165832 1040691195 707454566 1940409159 1496941637 802155678 70043094
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1852904719723238641) 959267582 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1886275660589293976) 1581165832 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2887952747013835913) 1040691195 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2642636687432341060) 707454566 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2687951022421000410) 1940409159 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (292414249036925402) 1496941637 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2975776364704547569) 802155678 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1801736222250019517) 70043094 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_14Odd : (word 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824) + (word 1844593115 0 0 0 0 0 0 0) * (word 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825) = (word 753473686 766928515 417889665 264804410 8351001 1340648389 347420605 411471814) := by
  exact scalar_horner_cells 1844593115 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825 753473686 766928515 417889665 264804410 8351001 1340648389 347420605 411471814
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1577026957200303427) 753473686 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1735882032741365629) 766928515 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1887094733311303726) 417889665 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2586835219923076703) 264804410 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1955601692476574295) 8351001 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1771945636732222831) 1340648389 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2841753625679976449) 347420605 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3414481722635531699) 411471814 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_14Join : (word 959267582 1581165832 1040691195 707454566 1940409159 1496941637 802155678 70043094) + (word 1591388166 0 0 0 0 0 0 0) * (word 753473686 766928515 417889665 264804410 8351001 1340648389 347420605 411471814) = (word 1674194050 725161483 908497364 635096552 736473001 1080046130 82687949 443992942) := by
  exact scalar_horner_cells 1591388166 959267582 1581165832 1040691195 707454566 1940409159 1496941637 802155678 70043094 753473686 766928515 417889665 264804410 8351001 1340648389 347420605 411471814 1674194050 725161483 908497364 635096552 736473001 1080046130 82687949 443992942
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1199069108252067458) 1674194050 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1220480964520119322) 725161483 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (665024668615395585) 908497364 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (421406605086066626) 635096552 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (13289686106063325) 736473001 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2133491982518506211) 1080046130 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (552881040223716108) 82687949 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (654811375512196218) 443992942 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_14 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) (word 1844593115 0 0 0 0 0 0 0) = (word 1674194050 725161483 908497364 635096552 736473001 1080046130 82687949 443992942) := by
  rw [natural_eval_four (n := 1),SecondEncoder21Double4,SecondEncoder21Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1591388166 0 0 0 0 0 0 0)*b) SecondEncoder21N2_14Even SecondEncoder21N2_14Odd) SecondEncoder21N2_14Join
theorem SecondEncoder21N1_2Even : (word 1624713849 1761100660 1476994589 146722837 1742104453 1293821580 1343569077 1924623416) + (word 1342663106 0 0 0 0 0 0 0) * (word 914652732 1237969181 1495765057 1475342327 907945674 1856047959 135587936 1858103121) = (word 1589602081 1116031011 464782428 213583365 435462453 1968929991 1659518595 861641525) := by
  exact scalar_horner_cells 1342663106 1624713849 1761100660 1476994589 146722837 1742104453 1293821580 1343569077 1924623416 914652732 1237969181 1495765057 1475342327 907945674 1856047959 135587936 1858103121 1589602081 1116031011 464782428 213583365 435462453 1968929991 1659518595 861641525
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1228070479683219441) 1589602081 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1662175547454836846) 1116031011 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2008308558754881631) 464782428 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1980887711329810499) 213583365 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1219065160474207897) 435462453 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2492047118809722234) 1968929991 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (182048920629458293) 1659518595 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2494806509634777242) 861641525 2147483647).mpr (by norm_num))
theorem SecondEncoder21N1_2Odd : (word 1972695935 2145512570 1955479497 2035724234 876340563 1421164144 1543848069 327625480) + (word 1342663106 0 0 0 0 0 0 0) * (word 1674194050 725161483 908497364 635096552 736473001 1080046130 82687949 443992942) = (word 385753943 1350718061 775943280 547214218 1718119683 969909287 842889938 1535850981) := by
  exact scalar_horner_cells 1342663106 1972695935 2145512570 1955479497 2035724234 876340563 1421164144 1543848069 327625480 1674194050 725161483 908497364 635096552 736473001 1080046130 82687949 443992942 385753943 1350718061 775943280 547214218 1718119683 969909287 842889938 1535850981
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2247878585192415235) 385753943 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (973647571261858768) 1350718061 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1219805894496532081) 775943280 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (852720711153934746) 547214218 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (988835127884141669) 1718119683 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1450138092950243924) 969909287 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (111022059976957663) 842889938 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (596132942875423332) 1535850981 2147483647).mpr (by norm_num))
theorem SecondEncoder21N1_2Join : (word 1589602081 1116031011 464782428 213583365 435462453 1968929991 1659518595 861641525) + (word 1286338376 0 0 0 0 0 0 0) * (word 385753943 1350718061 775943280 547214218 1718119683 969909287 842889938 1535850981) = (word 120918404 1069296735 1963782088 1492136522 450479392 1808874827 1444112305 640450007) := by
  exact scalar_horner_cells 1286338376 1589602081 1116031011 464782428 213583365 435462453 1968929991 1659518595 861641525 385753943 1350718061 775943280 547214218 1718119683 969909287 842889938 1535850981 120918404 1069296735 1963782088 1492136522 450479392 1808874827 1444112305 640450007
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (496210102163818649) 120918404 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1737480478136639947) 1069296735 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (998125619128095708) 1963782088 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (703902648719813333) 1492136522 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2210083283239317261) 450479392 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1247631539075827903) 1808874827 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1084241675653179283) 1444112305 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1975624057539188381) 640450007 2147483647).mpr (by norm_num))
theorem SecondEncoder21N1_2 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) (word 1342663106 0 0 0 0 0 0 0) = (word 120918404 1069296735 1963782088 1492136522 450479392 1808874827 1444112305 640450007) := by
  rw [natural_eval_four (n := 4),SecondEncoder21Double2,SecondEncoder21Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+0) = 2+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder21N2_2]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+1) = 6+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder21N2_6]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+2) = 10+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder21N2_10]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+3) = 14+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder21N2_14]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1286338376 0 0 0 0 0 0 0)*b) SecondEncoder21N1_2Even SecondEncoder21N1_2Odd) SecondEncoder21N1_2Join
theorem SecondEncoder21N2_3Even : (word 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197) + (word 1844593115 0 0 0 0 0 0 0) * (word 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545) = (word 1114275421 482929096 648888628 745559821 1886106916 1609283211 1343289006 1646610850) := by
  exact scalar_horner_cells 1844593115 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545 1114275421 482929096 648888628 745559821 1886106916 1609283211 1343289006 1646610850
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1394564308686701738) 1114275421 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3484092478138937979) 482929096 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3638598824285402239) 648888628 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3819371846007919138) 745559821 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1228642644785212721) 1886106916 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2644301286660821638) 1609283211 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1978985291056377192) 1343289006 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1785120749860240872) 1646610850 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_3Odd : (word 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592) + (word 1844593115 0 0 0 0 0 0 0) * (word 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735) = (word 962826283 1859967388 2132700868 651812514 2016546041 212472656 1189899573 1300898782) := by
  exact scalar_horner_cells 1844593115 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735 962826283 1859967388 2132700868 651812514 2016546041 212472656 1189899573 1300898782
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2275178731477496362) 962826283 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1420927608956947801) 1859967388 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (546702942274707433) 2132700868 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (241109972659252774) 651812514 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2999497837503403569) 2016546041 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (330776453240833139) 212472656 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1857001122319934424) 1189899573 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3353571248980727117) 1300898782 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_3Join : (word 1114275421 482929096 648888628 745559821 1886106916 1609283211 1343289006 1646610850) + (word 1591388166 0 0 0 0 0 0 0) * (word 962826283 1859967388 2132700868 651812514 2016546041 212472656 1189899573 1300898782) = (word 713113126 230946025 1127217623 1046756455 1832353671 605500131 1257706979 594393148) := by
  exact scalar_horner_cells 1591388166 1114275421 482929096 648888628 745559821 1886106916 1609283211 1343289006 1646610850 962826283 1859967388 2132700868 651812514 2016546041 212472656 1189899573 1300898782 713113126 230946025 1127217623 1046756455 1832353671 605500131 1257706979 594393148
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1532230353794242399) 713113126 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2959930090892059504) 230946025 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3393954923602016716) 1127217623 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1037286721975869145) 1046756455 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3209107507727657722) 1832353671 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (338126471966272107) 605500131 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1893592100543942124) 1257706979 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2070234928485224662) 594393148 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_3 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) (word 1844593115 0 0 0 0 0 0 0) = (word 713113126 230946025 1127217623 1046756455 1832353671 605500131 1257706979 594393148) := by
  rw [natural_eval_four (n := 1),SecondEncoder21Double4,SecondEncoder21Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1591388166 0 0 0 0 0 0 0)*b) SecondEncoder21N2_3Even SecondEncoder21N2_3Odd) SecondEncoder21N2_3Join
theorem SecondEncoder21N2_7Even : (word 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856) + (word 1844593115 0 0 0 0 0 0 0) * (word 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086) = (word 725514775 656266260 1614778517 226251037 1576515143 1445812447 1193450376 1613548198) := by
  exact scalar_horner_cells 1844593115 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086 725514775 656266260 1614778517 226251037 1576515143 1445812447 1193450376 1613548198
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2495906976756137407) 725514775 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1349972074439226158) 656266260 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (123884240106377335) 1614778517 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2987984243873638767) 226251037 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (435820572100724039) 1576515143 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2330715727826034089) 1445812447 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1536370105745541783) 1193450376 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1419110204037490746) 1613548198 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_7Odd : (word 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752) + (word 1844593115 0 0 0 0 0 0 0) * (word 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067) = (word 878432015 1257419655 1222352684 80935165 1477105657 284323268 467250047 1430514740) := by
  exact scalar_horner_cells 1844593115 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067 878432015 1257419655 1222352684 80935165 1477105657 284323268 467250047 1430514740
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1665823043896700056) 878432015 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2645478800984732063) 1257419655 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3719379903311763082) 1222352684 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1052394405905646263) 80935165 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1732566501236684766) 1477105657 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1363551493635559436) 284323268 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1704072929136705765) 467250047 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1681206560733936457) 1430514740 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_7Join : (word 725514775 656266260 1614778517 226251037 1576515143 1445812447 1193450376 1613548198) + (word 1591388166 0 0 0 0 0 0 0) * (word 878432015 1257419655 1222352684 80935165 1477105657 284323268 467250047 1430514740) = (word 551160216 1495196881 525330993 249125770 624724675 1364952885 126969275 1849556208) := by
  exact scalar_horner_cells 1591388166 725514775 656266260 1614778517 226251037 1576515143 1445812447 1193450376 1613548198 878432015 1257419655 1222352684 80935165 1477105657 284323268 467250047 1430514740 551160216 1495196881 525330993 249125770 624724675 1364952885 126969275 1849556208
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1397926314032049265) 551160216 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2001042759319068990) 1495196881 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1945237597610716061) 525330993 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (128799264020508427) 249125770 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2350648464057970205) 624724675 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (452468685459458935) 1364952885 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (743576196552194178) 126969275 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2276504230138115038) 1849556208 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_7 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) (word 1844593115 0 0 0 0 0 0 0) = (word 551160216 1495196881 525330993 249125770 624724675 1364952885 126969275 1849556208) := by
  rw [natural_eval_four (n := 1),SecondEncoder21Double4,SecondEncoder21Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1591388166 0 0 0 0 0 0 0)*b) SecondEncoder21N2_7Even SecondEncoder21N2_7Odd) SecondEncoder21N2_7Join
theorem SecondEncoder21N2_11Even : (word 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563) + (word 1844593115 0 0 0 0 0 0 0) * (word 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138) = (word 1072231625 1552574570 1947279104 320480272 1005071795 1609068496 1213541257 1805774471) := by
  exact scalar_horner_cells 1844593115 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138 1072231625 1552574570 1947279104 320480272 1005071795 1609068496 1213541257 1805774471
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2471685590652719843) 1072231625 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1980786499617034947) 1552574570 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (960675782788062191) 1947279104 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3524907876441401852) 320480272 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1104634463393892177) 1005071795 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2294857097591291666) 1609068496 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3726152712390787900) 1213541257 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3757541573065637433) 1805774471 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_11Odd : (word 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091) + (word 1844593115 0 0 0 0 0 0 0) * (word 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183) = (word 1733743146 406346332 783337315 168177525 1765545805 133038459 494917903 1646512679) := by
  exact scalar_horner_cells 1844593115 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183 1733743146 406346332 783337315 168177525 1765545805 133038459 494917903 1646512679
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2568709065694448536) 1733743146 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (853931719991283100) 406346332 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (669473576001987084) 783337315 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3111525494808999821) 168177525 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (147200460202584890) 1765545805 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3342776773084849651) 133038459 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (807685962536903898) 494917903 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (242402009337654136) 1646512679 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_11Join : (word 1072231625 1552574570 1947279104 320480272 1005071795 1609068496 1213541257 1805774471) + (word 1591388166 0 0 0 0 0 0 0) * (word 1733743146 406346332 783337315 168177525 1765545805 133038459 494917903 1646512679) = (word 1446362017 896772275 1442207773 1165210457 237578010 856917388 1315463617 1964126638) := by
  exact scalar_horner_cells 1591388166 1072231625 1552574570 1947279104 320480272 1005071795 1609068496 1213541257 1805774471 1733743146 406346332 783337315 168177525 1765545805 133038459 494917903 1646512679 1446362017 896772275 1442207773 1165210457 237578010 856917388 1315463617 1964126638
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2759058326500241861) 1446362017 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (646654745594881682) 896772275 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1246593735024493394) 1442207773 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (267635723392649422) 1165210457 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2809668701613015425) 237578010 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (211715830884544690) 856917388 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (787606495189277155) 1315463617 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2620240794335331185) 1964126638 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_11 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) (word 1844593115 0 0 0 0 0 0 0) = (word 1446362017 896772275 1442207773 1165210457 237578010 856917388 1315463617 1964126638) := by
  rw [natural_eval_four (n := 1),SecondEncoder21Double4,SecondEncoder21Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1591388166 0 0 0 0 0 0 0)*b) SecondEncoder21N2_11Even SecondEncoder21N2_11Odd) SecondEncoder21N2_11Join
theorem SecondEncoder21N2_15Even : (word 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518) + (word 1844593115 0 0 0 0 0 0 0) * (word 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376) = (word 923277586 339989724 467765628 1104687920 133401558 1662314620 91900853 483028728) := by
  exact scalar_horner_cells 1844593115 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376 923277586 339989724 467765628 1104687920 133401558 1662314620 91900853 483028728
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3271371853838129749) 923277586 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3414624452917163817) 339989724 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2997298207109706702) 467765628 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1677986101589271616) 1104687920 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3840073813238623810) 133401558 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1936584154478323310) 1662314620 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2701459313334896087) 91900853 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (174028832535601758) 483028728 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_15Odd : (word 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715) + (word 1844593115 0 0 0 0 0 0 0) * (word 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641) = (word 674105479 180572331 1422614211 2043617574 212610456 116675882 1138545151 1266576105) := by
  exact scalar_horner_cells 1844593115 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641 674105479 180572331 1422614211 2043617574 212610456 116675882 1138545151 1266576105
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (59448015232409912) 674105479 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3785809422671906161) 180572331 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2901795495703797633) 1422614211 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3533334893905659499) 2043617574 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (586422621795869967) 212610456 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (404653717417695319) 116675882 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2167896876067650701) 1138545151 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2117046235108730430) 1266576105 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_15Join : (word 923277586 339989724 467765628 1104687920 133401558 1662314620 91900853 483028728) + (word 1591388166 0 0 0 0 0 0 0) * (word 674105479 180572331 1422614211 2043617574 212610456 116675882 1138545151 1266576105) = (word 1349604772 90161890 431615314 320084759 2126279873 1537066821 770090769 675652953) := by
  exact scalar_horner_cells 1591388166 923277586 339989724 467765628 1104687920 133401558 1662314620 91900853 483028728 674105479 180572331 1422614211 2043617574 212610456 116675882 1138545151 1266576105 1349604772 90161890 431615314 320084759 2126279873 1537066821 770090769 675652953
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1072763482839639100) 1349604772 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (287360671000424670) 90161890 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2263931420636592654) 431615314 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3252188824197917204) 320084759 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (338345763779665254) 2126279873 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (185676619534727032) 1537066821 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1811867279849983919) 770090769 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2015614225318402158) 675652953 2147483647).mpr (by norm_num))
theorem SecondEncoder21N2_15 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) (word 1844593115 0 0 0 0 0 0 0) = (word 1349604772 90161890 431615314 320084759 2126279873 1537066821 770090769 675652953) := by
  rw [natural_eval_four (n := 1),SecondEncoder21Double4,SecondEncoder21Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1591388166 0 0 0 0 0 0 0)*b) SecondEncoder21N2_15Even SecondEncoder21N2_15Odd) SecondEncoder21N2_15Join
theorem SecondEncoder21N1_3Even : (word 713113126 230946025 1127217623 1046756455 1832353671 605500131 1257706979 594393148) + (word 1342663106 0 0 0 0 0 0 0) * (word 551160216 1495196881 525330993 249125770 624724675 1364952885 126969275 1849556208) = (word 1432225894 209095841 263736982 1337322073 1285529883 1262047432 1723347042 1252193964) := by
  exact scalar_horner_cells 1342663106 713113126 230946025 1127217623 1046756455 1832353671 605500131 1257706979 594393148 551160216 1495196881 525330993 249125770 624724675 1364952885 126969275 1849556208 1432225894 209095841 263736982 1337322073 1285529883 1262047432 1723347042 1252193964
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (740022488231304022) 1432225894 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2007545688555918411) 209095841 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (705342543866661881) 263736982 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (334491981179598075) 1337322073 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (838794774362694221) 1285529883 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1832671880723260941) 1262047432 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (170476962395775129) 1723347042 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2483330883549255196) 1252193964 2147483647).mpr (by norm_num))
theorem SecondEncoder21N1_3Odd : (word 1446362017 896772275 1442207773 1165210457 237578010 856917388 1315463617 1964126638) + (word 1342663106 0 0 0 0 0 0 0) * (word 1349604772 90161890 431615314 320084759 2126279873 1537066821 770090769 675652953) = (word 302015514 108934002 1149666305 1935365522 895543898 327860149 803391128 2034752653) := by
  exact scalar_horner_cells 1342663106 1446362017 896772275 1442207773 1165210457 237578010 856917388 1315463617 1964126638 1349604772 90161890 431615314 320084759 2126279873 1537066821 770090769 675652953 302015514 108934002 1149666305 1935365522 895543898 327860149 803391128 2034752653
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1812064536492303849) 302015514 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (121057044167002615) 108934002 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (579513959534613057) 1149666305 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (429765997867411911) 1935365522 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2854877538745043548) 895543898 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2063762912870323414) 327860149 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1033972465122932131) 803391128 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (907174294417178656) 2034752653 2147483647).mpr (by norm_num))
theorem SecondEncoder21N1_3Join : (word 1432225894 209095841 263736982 1337322073 1285529883 1262047432 1723347042 1252193964) + (word 1286338376 0 0 0 0 0 0 0) * (word 302015514 108934002 1149666305 1935365522 895543898 327860149 803391128 2034752653) = (word 1714794610 1554098784 1084314709 647302936 873833001 2127724960 273919621 863610006) := by
  exact scalar_horner_cells 1286338376 1432225894 209095841 263736982 1337322073 1285529883 1262047432 1723347042 1252193964 302015514 108934002 1149666305 1935365522 895543898 327860149 803391128 2034752653 1714794610 1554098784 1084314709 647302936 873833001 2127724960 273919621 863610006
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (388494147237791158) 1714794610 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (140125987432956593) 1554098784 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1478859887979357662) 1084314709 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2489534943873194345) 647302936 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1151972484675559531) 873833001 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (421739092881825456) 2127724960 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1033432840607675170) 273919621 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2617380424473905492) 863610006 2147483647).mpr (by norm_num))
theorem SecondEncoder21N1_3 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) (word 1342663106 0 0 0 0 0 0 0) = (word 1714794610 1554098784 1084314709 647302936 873833001 2127724960 273919621 863610006) := by
  rw [natural_eval_four (n := 4),SecondEncoder21Double2,SecondEncoder21Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+0) = 3+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder21N2_3]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+1) = 7+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder21N2_7]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+2) = 11+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder21N2_11]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+3) = 15+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder21N2_15]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1286338376 0 0 0 0 0 0 0)*b) SecondEncoder21N1_3Even SecondEncoder21N1_3Odd) SecondEncoder21N1_3Join
theorem SecondEncoder21N0_0Even : (word 1533059379 685524102 1241580744 1546973306 920965794 1076601957 1954342329 1406498909) + (word 1099235362 0 0 0 0 0 0 0) * (word 450728249 566814268 1532536452 735223674 71740277 485599066 173872905 24746241) = (word 1714116804 268564529 555553045 419339408 323021997 1926670452 450166619 1161958027) := by
  exact scalar_horner_cells 1099235362 1533059379 685524102 1241580744 1546973306 920965794 1076601957 1954342329 1406498909 450728249 566814268 1532536452 735223674 71740277 485599066 173872905 24746241 1714116804 268564529 555553045 419339408 323021997 1926670452 450166619 1161958027
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (495456431486200517) 1714116804 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (623062287757269118) 268564529 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1684618262833996368) 555553045 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (808183862987333294) 419339408 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (78859450279041068) 323021997 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (533787666177973849) 1926670452 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (191127247624008939) 450166619 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (27201944590273151) 1161958027 2147483647).mpr (by norm_num))
theorem SecondEncoder21N0_0Odd : (word 120918404 1069296735 1963782088 1492136522 450479392 1808874827 1444112305 640450007) + (word 1099235362 0 0 0 0 0 0 0) * (word 1714794610 1554098784 1084314709 647302936 873833001 2127724960 273919621 863610006) = (word 1809971238 545203640 280508313 2079587344 1219455347 2094080315 2040859378 781949898) := by
  exact scalar_horner_cells 1099235362 120918404 1069296735 1963782088 1492136522 450479392 1808874827 1444112305 640450007 1714794610 1554098784 1084314709 647302936 873833001 2127724960 273919621 863610006 1809971238 545203640 280508313 2079587344 1219455347 2094080315 2040859378 781949898
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1884962873999917224) 1809971238 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1708320340483296543) 545203640 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1191917073633321746) 280508313 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (711538278669759354) 2079587344 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (960548135632260754) 1219455347 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2338870518450910347) 2094080315 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (301102135192950107) 2040859378 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (949310658212682179) 781949898 2147483647).mpr (by norm_num))
theorem SecondEncoder21N0_0Join : (word 1714116804 268564529 555553045 419339408 323021997 1926670452 450166619 1161958027) + (word 297485745 0 0 0 0 0 0 0) * (word 1809971238 545203640 280508313 2079587344 1219455347 2094080315 2040859378 781949898) = (word 1040057053 385749726 529247356 1350300937 1342666760 1606872357 1401204602 752424604) := by
  exact scalar_horner_cells 297485745 1714116804 268564529 555553045 419339408 323021997 1926670452 450166619 1161958027 1809971238 545203640 280508313 2079587344 1219455347 2094080315 2040859378 781949898 1040057053 385749726 529247356 1350300937 1342666760 1606872357 1401204602 752424604
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (538440643879119114) 1040057053 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (162190311290676329) 385749726 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (83447225027051230) 529247356 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (618647590741750688) 1350300937 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (362770582719550512) 1342666760 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (622959044524280127) 1606872357 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (607126572954733229) 1401204602 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (232618949121162037) 752424604 2147483647).mpr (by norm_num))
theorem SecondEncoder21N0_0 : naturalEval (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) (word 1099235362 0 0 0 0 0 0 0) = (word 1040057053 385749726 529247356 1350300937 1342666760 1606872357 1401204602 752424604) := by
  rw [natural_eval_four (n := 16),SecondEncoder21Double0,SecondEncoder21Twice0]
  have hl0 : laneCoefficients 16 0 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+0) = 0+4*j.val
    omega
  rw [hl0]
  rw [SecondEncoder21N1_0]
  have hl1 : laneCoefficients 16 1 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+1) = 1+4*j.val
    omega
  rw [hl1]
  rw [SecondEncoder21N1_1]
  have hl2 : laneCoefficients 16 2 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+2) = 2+4*j.val
    omega
  rw [hl2]
  rw [SecondEncoder21N1_2]
  have hl3 : laneCoefficients 16 3 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+3) = 3+4*j.val
    omega
  rw [hl3]
  rw [SecondEncoder21N1_3]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 297485745 0 0 0 0 0 0 0)*b) SecondEncoder21N0_0Even SecondEncoder21N0_0Odd) SecondEncoder21N0_0Join
theorem SecondEncoder21Actual : ConcreteProjection.secondEncoder FinalMessageValues
    (parentIndex (pinnedQueries ⟨21,by omega⟩)) = Second21Value := by
  unfold ConcreteProjection.secondEncoder
  change naturalEval FinalMessageValues (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine16X ⟨46968,by omega⟩)) = _
  rw [SecondEncoder21X]
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1099235362:ZMod AspisCircleGroupOrder.P) = (word 1099235362 0 0 0 0 0 0 0) from embedded_scalar_word 1099235362,Second21Value]
  simpa only [Nat.one_mul,Nat.zero_add] using SecondEncoder21N0_0
#print axioms SecondEncoder21X
#print axioms SecondEncoder21Actual
end AspisRefine.PinnedArithmetic
