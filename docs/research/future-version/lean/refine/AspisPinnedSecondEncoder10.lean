import AspisPinnedSecondEncoder09
import AspisPinnedNaturalEvalCells
import AspisPinnedScalarHornerCells
import R1NaturalEmbedding
import AspisPinnedFinalCoordinates
import AspisPinnedSecondValue10
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 AspisCircleTensorBinding AspisCircleGroupOrder
open AspisRefine.Pinned
attribute [local irreducible] naturalEval FinalMessageValues word
theorem CirclePower81797120 : (g^(81797120:Nat)).val = (54458124,88513486) := by
  exact circle_power_even 40898560 343411812 812121733 54458124 88513486 CirclePower40898560 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-541610036589799945) 54458124 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (557784391788220392) 88513486 2147483647).mpr (by norm_num))
theorem SecondEncoder10X : AspisV5FriReleasedLineGeometry.storedLine16X ⟨912,by omega⟩ = (54458124:ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine16X AspisV5FriReleasedLineGeometry.storedLine16Point AspisV5FriReleasedLineGeometry.line16Point
  change AspisCircleGroupOrder.X (g^(81797120:Int)) = _
  exact circle_nat_coordinate 81797120 54458124 88513486 CirclePower81797120
theorem SecondEncoder10Double0 : doubledFactor ((word 54458124 0 0 0 0 0 0 0)) 1 = (word 1083864634 0 0 0 0 0 0 0) := by
  have h : doubledFactor (54458124 : ZMod AspisCircleGroupOrder.P) 1 = 1083864634 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5931374539198751) 1083864634 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (54458124:ZMod AspisCircleGroupOrder.P) = (word 54458124 0 0 0 0 0 0 0) from embedded_scalar_word 54458124,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1083864634:ZMod AspisCircleGroupOrder.P) = (word 1083864634 0 0 0 0 0 0 0) from embedded_scalar_word 1083864634] at hm
  exact hm
theorem SecondEncoder10Double1 : doubledFactor ((word 1083864634 0 0 0 0 0 0 0)) 1 = (word 704211845 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1083864634 : ZMod AspisCircleGroupOrder.P) 1 = 704211845 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2349525089671907911) 704211845 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1083864634:ZMod AspisCircleGroupOrder.P) = (word 1083864634 0 0 0 0 0 0 0) from embedded_scalar_word 1083864634,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (704211845:ZMod AspisCircleGroupOrder.P) = (word 704211845 0 0 0 0 0 0 0) from embedded_scalar_word 704211845] at hm
  exact hm
theorem SecondEncoder10Double2 : doubledFactor ((word 704211845 0 0 0 0 0 0 0)) 1 = (word 2068595708 0 0 0 0 0 0 0) := by
  have h : doubledFactor (704211845 : ZMod AspisCircleGroupOrder.P) 1 = 2068595708 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (991828645276608049) 2068595708 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (704211845:ZMod AspisCircleGroupOrder.P) = (word 704211845 0 0 0 0 0 0 0) from embedded_scalar_word 704211845,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (2068595708:ZMod AspisCircleGroupOrder.P) = (word 2068595708 0 0 0 0 0 0 0) from embedded_scalar_word 2068595708] at hm
  exact hm
theorem SecondEncoder10Double3 : doubledFactor ((word 2068595708 0 0 0 0 0 0 0)) 1 = (word 484786259 0 0 0 0 0 0 0) := by
  have h : doubledFactor (2068595708 : ZMod AspisCircleGroupOrder.P) 1 = 484786259 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (8558176406312042527) 484786259 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (2068595708:ZMod AspisCircleGroupOrder.P) = (word 2068595708 0 0 0 0 0 0 0) from embedded_scalar_word 2068595708,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (484786259:ZMod AspisCircleGroupOrder.P) = (word 484786259 0 0 0 0 0 0 0) from embedded_scalar_word 484786259] at hm
  exact hm
theorem SecondEncoder10Double4 : doubledFactor ((word 484786259 0 0 0 0 0 0 0)) 1 = (word 643498826 0 0 0 0 0 0 0) := by
  have h : doubledFactor (484786259 : ZMod AspisCircleGroupOrder.P) 1 = 643498826 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (470035433830430161) 643498826 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (484786259:ZMod AspisCircleGroupOrder.P) = (word 484786259 0 0 0 0 0 0 0) from embedded_scalar_word 484786259,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (643498826:ZMod AspisCircleGroupOrder.P) = (word 643498826 0 0 0 0 0 0 0) from embedded_scalar_word 643498826] at hm
  exact hm
theorem SecondEncoder10Double5 : doubledFactor ((word 643498826 0 0 0 0 0 0 0)) 1 = (word 877279260 0 0 0 0 0 0 0) := by
  have h : doubledFactor (643498826 : ZMod AspisCircleGroupOrder.P) 1 = 877279260 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (828181478126756551) 877279260 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (643498826:ZMod AspisCircleGroupOrder.P) = (word 643498826 0 0 0 0 0 0 0) from embedded_scalar_word 643498826,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (877279260:ZMod AspisCircleGroupOrder.P) = (word 877279260 0 0 0 0 0 0 0) from embedded_scalar_word 877279260] at hm
  exact hm
theorem SecondEncoder10Twice0 : doubledFactor (word 54458124 0 0 0 0 0 0 0) 2 = (word 704211845 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder10Double0,SecondEncoder10Double1]
theorem SecondEncoder10Twice2 : doubledFactor (word 704211845 0 0 0 0 0 0 0) 2 = (word 484786259 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder10Double2,SecondEncoder10Double3]
theorem SecondEncoder10Twice4 : doubledFactor (word 484786259 0 0 0 0 0 0 0) 2 = (word 877279260 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder10Double4,SecondEncoder10Double5]
theorem SecondEncoder10N2_0Even : (word 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200) + (word 484786259 0 0 0 0 0 0 0) * (word 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909) = (word 1798506349 1134429754 1072050853 1900395494 1697910538 2113919321 1840963224 601821713) := by
  exact scalar_horner_cells 484786259 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909 1798506349 1134429754 1072050853 1900395494 1697910538 2113919321 1840963224 601821713
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (364362386101376028) 1798506349 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (391741597198223466) 1134429754 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (768321453993161232) 1072050853 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (17360422911500666) 1900395494 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (660034256711596985) 1697910538 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (515387669995441316) 2113919321 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (104707267199426864) 1840963224 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (892538000076518631) 601821713 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_0Odd : (word 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927) + (word 484786259 0 0 0 0 0 0 0) * (word 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409) = (word 216319228 1094530639 1158827205 616376262 2078408589 132877962 1414216152 1049771795) := by
  exact scalar_horner_cells 484786259 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409 216319228 1094530639 1158827205 616376262 2078408589 132877962 1414216152 1049771795
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (631616153157688805) 216319228 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (453145584919472971) 1094530639 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (338790695654067222) 1158827205 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (555864198338281648) 616376262 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (289569482326178748) 2078408589 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (862802510807103978) 132877962 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (834839292149716485) 1414216152 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (534368941879677858) 1049771795 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_0Join : (word 1798506349 1134429754 1072050853 1900395494 1697910538 2113919321 1840963224 601821713) + (word 643498826 0 0 0 0 0 0 0) * (word 216319228 1094530639 1158827205 616376262 2078408589 132877962 1414216152 1049771795) = (word 1158939065 1922315617 181419563 1506727005 1153745541 875576122 1714512858 1097035485) := by
  exact scalar_horner_cells 643498826 1798506349 1134429754 1072050853 1900395494 1697910538 2113919321 1840963224 601821713 216319228 1094530639 1158827205 616376262 2078408589 132877962 1414216152 1049771795 1158939065 1922315617 181419563 1506727005 1153745541 875576122 1714512858 1097035485
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (139201171057732677) 1158939065 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (704329182351959568) 1922315617 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (745703947026412183) 181419563 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (396637402871663906) 1506727005 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1337453488667727052) 1153745541 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (85506814662191933) 875576122 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (910046435363200776) 1714512858 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (675526918252234383) 1097035485 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_0 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) (word 484786259 0 0 0 0 0 0 0) = (word 1158939065 1922315617 181419563 1506727005 1153745541 875576122 1714512858 1097035485) := by
  rw [natural_eval_four (n := 1),SecondEncoder10Double4,SecondEncoder10Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 643498826 0 0 0 0 0 0 0)*b) SecondEncoder10N2_0Even SecondEncoder10N2_0Odd) SecondEncoder10N2_0Join
theorem SecondEncoder10N2_4Even : (word 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626) + (word 484786259 0 0 0 0 0 0 0) * (word 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860) = (word 607196585 832142264 989401494 606097804 1607292543 2001170932 1872335832 2062541970) := by
  exact scalar_horner_cells 484786259 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860 607196585 832142264 989401494 606097804 1607292543 2001170932 1872335832 2062541970
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (691901536405345305) 607196585 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (799278386154980558) 832142264 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1186109894730769) 989401494 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (735426378479357122) 606097804 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (969838908338747341) 1607292543 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (304653506169716853) 2001170932 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (451834624240195956) 1872335832 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (100878621905984366) 2062541970 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_4Odd : (word 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811) + (word 484786259 0 0 0 0 0 0 0) * (word 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635) = (word 1657444406 591050206 1878896349 2118995652 360202745 1294514135 570840839 374777954) := by
  exact scalar_horner_cells 484786259 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635 1657444406 591050206 1878896349 2118995652 360202745 1294514135 570840839 374777954
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (610262633775000307) 1657444406 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (940465578754198770) 591050206 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (897028015997315689) 1878896349 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (647677601868105747) 2118995652 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (35545274239398271) 360202745 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (869569026782007039) 1294514135 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (387457426888411667) 570840839 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (242692551865940276) 374777954 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_4Join : (word 607196585 832142264 989401494 606097804 1607292543 2001170932 1872335832 2062541970) + (word 643498826 0 0 0 0 0 0 0) * (word 1657444406 591050206 1878896349 2118995652 360202745 1294514135 570840839 374777954) = (word 1331043079 892084871 729294237 1273635787 1833454363 432017053 1545790486 1635603218) := by
  exact scalar_horner_cells 643498826 607196585 832142264 989401494 606097804 1607292543 2001170932 1872335832 2062541970 1657444406 591050206 1878896349 2118995652 360202745 1294514135 570840839 374777954 1331043079 892084871 729294237 1273635787 1833454363 432017053 1545790486 1635603218
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1066563530028463941) 1331043079 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (380340114500200420) 892084871 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1209067595746587768) 729294237 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1363571214967202356) 1273635787 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (231790045136769913) 1833454363 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (833018328114076442) 432017053 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (367335411601690846) 1545790486 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (241169175472223974) 1635603218 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_4 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) (word 484786259 0 0 0 0 0 0 0) = (word 1331043079 892084871 729294237 1273635787 1833454363 432017053 1545790486 1635603218) := by
  rw [natural_eval_four (n := 1),SecondEncoder10Double4,SecondEncoder10Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 643498826 0 0 0 0 0 0 0)*b) SecondEncoder10N2_4Even SecondEncoder10N2_4Odd) SecondEncoder10N2_4Join
theorem SecondEncoder10N2_8Even : (word 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522) + (word 484786259 0 0 0 0 0 0 0) * (word 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864) = (word 753390288 408104131 809756969 577201341 215590183 1352518928 360051880 181777521) := by
  exact scalar_horner_cells 484786259 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864 753390288 408104131 809756969 577201341 215590183 1352518928 360051880 181777521
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (985095851083844582) 753390288 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (575201180269682665) 408104131 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (178759739336670999) 809756969 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (168698406703249440) 577201341 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (610031322574560420) 215590183 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (547376744553542801) 1352518928 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (57916762441281198) 360051880 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (517109318588001298) 181777521 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_8Odd : (word 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772) + (word 484786259 0 0 0 0 0 0 0) * (word 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549) = (word 325705110 1453696979 66763325 599801458 139293142 1184541243 1043107276 192497052) := by
  exact scalar_horner_cells 484786259 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549 325705110 1453696979 66763325 599801458 139293142 1184541243 1043107276 192497052
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (364021409322587776) 325705110 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (997114168852659128) 1453696979 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (568481701449395212) 66763325 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (124214655220294990) 599801458 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (720651707701061636) 139293142 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (545303213632916855) 1184541243 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (53365817927097841) 1043107276 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (142987005519808963) 192497052 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_8Join : (word 753390288 408104131 809756969 577201341 215590183 1352518928 360051880 181777521) + (word 643498826 0 0 0 0 0 0 0) * (word 325705110 1453696979 66763325 599801458 139293142 1184541243 1043107276 192497052) = (word 356375992 690287251 164411760 1643202002 421590036 1668469101 1445315838 832098486) := by
  exact scalar_horner_cells 643498826 753390288 408104131 809756969 577201341 215590183 1352518928 360051880 181777521 325705110 1453696979 66763325 599801458 139293142 1184541243 1043107276 192497052 356375992 690287251 164411760 1643202002 421590036 1668469101 1445315838 832098486
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (209590856660591148) 356375992 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (935452299754350785) 690287251 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (42962122067113419) 164411760 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (385971534633289649) 1643202002 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (89634973562441475) 421590036 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (762250900571599646) 1668469101 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (671238307858109856) 1445315838 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (123871627152238473) 832098486 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_8 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) (word 484786259 0 0 0 0 0 0 0) = (word 356375992 690287251 164411760 1643202002 421590036 1668469101 1445315838 832098486) := by
  rw [natural_eval_four (n := 1),SecondEncoder10Double4,SecondEncoder10Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 643498826 0 0 0 0 0 0 0)*b) SecondEncoder10N2_8Even SecondEncoder10N2_8Odd) SecondEncoder10N2_8Join
theorem SecondEncoder10N2_12Even : (word 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325) + (word 484786259 0 0 0 0 0 0 0) * (word 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738) = (word 940469624 260834535 263323618 596544149 650279404 1069090777 1914127272 1791073935) := by
  exact scalar_horner_cells 484786259 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738 940469624 260834535 263323618 596544149 650279404 1069090777 1914127272 1791073935
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (373716136814904263) 940469624 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (382545901696966134) 260834535 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (578998865368184597) 263323618 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (64482343888641506) 596544149 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (794720244558177848) 650279404 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (87031382216188592) 1069090777 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (915892304809260355) 1914127272 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (863303365781322467) 1791073935 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_12Odd : (word 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223) + (word 484786259 0 0 0 0 0 0 0) * (word 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288) = (word 40179273 717684011 1012985538 1749973488 1773437756 84861484 1918050760 1145880566) := by
  exact scalar_horner_cells 484786259 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288 40179273 717684011 1012985538 1749973488 1773437756 84861484 1918050760 1145880566
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (508165214412888869) 40179273 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (274831466052333989) 717684011 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (204583114430957630) 1012985538 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (415775487466682044) 1749973488 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (196111936449088948) 1773437756 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (788106123209018748) 84861484 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (669350955820456829) 1918050760 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (937715415113916815) 1145880566 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_12Join : (word 940469624 260834535 263323618 596544149 650279404 1069090777 1914127272 1791073935) + (word 643498826 0 0 0 0 0 0 0) * (word 40179273 717684011 1012985538 1749973488 1773437756 84861484 1918050760 1145880566) = (word 1530163229 790835727 1670446926 1295847585 8052039 1372909676 1272862602 1679447802) := by
  exact scalar_horner_cells 643498826 940469624 260834535 263323618 596544149 650279404 1069090777 1914127272 1791073935 40179273 717684011 1012985538 1749973488 1773437756 84861484 1918050760 1145880566 1530163229 790835727 1670446926 1295847585 8052039 1372909676 1272862602 1679447802
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (25855315945503122) 1530163229 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (461828818778305621) 790835727 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (651855004721302006) 1670446926 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1126105885655669237) 1295847585 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1141205114620353860) 8052039 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (54608266395708561) 1372909676 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1234263414182535032) 1272862602 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (737372800748289451) 1679447802 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_12 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) (word 484786259 0 0 0 0 0 0 0) = (word 1530163229 790835727 1670446926 1295847585 8052039 1372909676 1272862602 1679447802) := by
  rw [natural_eval_four (n := 1),SecondEncoder10Double4,SecondEncoder10Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 643498826 0 0 0 0 0 0 0)*b) SecondEncoder10N2_12Even SecondEncoder10N2_12Odd) SecondEncoder10N2_12Join
theorem SecondEncoder10N1_0Even : (word 1158939065 1922315617 181419563 1506727005 1153745541 875576122 1714512858 1097035485) + (word 704211845 0 0 0 0 0 0 0) * (word 1331043079 892084871 729294237 1273635787 1833454363 432017053 1545790486 1635603218) = (word 2096047657 1253003801 552245253 331428490 1188113161 1060774839 1464060828 397556099) := by
  exact scalar_horner_cells 704211845 1158939065 1922315617 181419563 1506727005 1153745541 875576122 1714512858 1097035485 1331043079 892084871 729294237 1273635787 1833454363 432017053 1545790486 1635603218 2096047657 1253003801 552245253 331428490 1188113161 1060774839 1464060828 397556099
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (937336303596009820) 2096047657 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (628216734825812612) 1253003801 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (513577640367056828) 552245253 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (896909408928024020) 331428490 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1291140280845275276) 1188113161 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (304231526840168907) 1060774839 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1088563971844019528) 1464060828 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1151811160932752695) 397556099 2147483647).mpr (by norm_num))
theorem SecondEncoder10N1_0Odd : (word 356375992 690287251 164411760 1643202002 421590036 1668469101 1445315838 832098486) + (word 704211845 0 0 0 0 0 0 0) * (word 1530163229 790835727 1670446926 1295847585 8052039 1372909676 1272862602 1679447802) = (word 829800529 57039223 1348168816 395003255 1286201665 661817221 123403260 2040528327) := by
  exact scalar_horner_cells 704211845 356375992 690287251 164411760 1643202002 421590036 1668469101 1445315838 832098486 1530163229 790835727 1670446926 1295847585 8052039 1372909676 1272862602 1679447802 829800529 57039223 1348168816 395003255 1286201665 661817221 123403260 2040528327
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1077559071001623497) 829800529 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (556915887092873566) 57039223 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1176348511897450230) 1348168816 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (912551220314846327) 395003255 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5670341661791991) 1286201665 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (966819257622781321) 661817221 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (896364922831236528) 123403260 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1182687036059713176) 2040528327 2147483647).mpr (by norm_num))
theorem SecondEncoder10N1_0Join : (word 2096047657 1253003801 552245253 331428490 1188113161 1060774839 1464060828 397556099) + (word 2068595708 0 0 0 0 0 0 0) * (word 829800529 57039223 1348168816 395003255 1286201665 661817221 123403260 2040528327) = (word 819873763 745793737 1995596143 386503841 405001744 1441458385 1319934910 433542109) := by
  exact scalar_horner_cells 2068595708 2096047657 1253003801 552245253 331428490 1188113161 1060774839 1464060828 397556099 829800529 57039223 1348168816 395003255 1286201665 661817221 123403260 2040528327 819873763 745793737 1995596143 386503841 405001744 1441458385 1319934910 433542109
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1716521814881577189) 819873763 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (117991093138458685) 745793737 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2788816226989286981) 1995596143 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (817102038270458030) 386503841 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2660631245029566981) 405001744 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1369032263901862307) 1441458385 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (255271455453268908) 1319934910 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4221028139682176615) 433542109 2147483647).mpr (by norm_num))
theorem SecondEncoder10N1_0 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) (word 704211845 0 0 0 0 0 0 0) = (word 819873763 745793737 1995596143 386503841 405001744 1441458385 1319934910 433542109) := by
  rw [natural_eval_four (n := 4),SecondEncoder10Double2,SecondEncoder10Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+0) = 0+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder10N2_0]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+1) = 4+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder10N2_4]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+2) = 8+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder10N2_8]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+3) = 12+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder10N2_12]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2068595708 0 0 0 0 0 0 0)*b) SecondEncoder10N1_0Even SecondEncoder10N1_0Odd) SecondEncoder10N1_0Join
theorem SecondEncoder10N2_1Even : (word 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410) + (word 484786259 0 0 0 0 0 0 0) * (word 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958) = (word 1433995790 1882521254 801924968 452571603 50069928 252086606 1270999844 1524330113) := by
  exact scalar_horner_cells 484786259 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958 1433995790 1882521254 801924968 452571603 50069928 252086606 1270999844 1524330113
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (601273780253801324) 1433995790 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (326279428733051860) 1882521254 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (555493729677435443) 801924968 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (504909687598487668) 452571603 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (362891169076183671) 50069928 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (619103118169705291) 252086606 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (396545857555548782) 1270999844 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (166487702084810532) 1524330113 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_1Odd : (word 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642) + (word 484786259 0 0 0 0 0 0 0) * (word 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752) = (word 386177301 667045894 1625935520 1150420761 1020583541 573389803 2027816089 63688764) := by
  exact scalar_horner_cells 484786259 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752 386177301 667045894 1625935520 1150420761 1020583541 573389803 2027816089 63688764
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (284533079578435181) 386177301 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (667888052201893564) 667045894 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (157624193214173668) 1625935520 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (952422203471866164) 1150420761 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (727812434821215066) 1020583541 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (659364745347869295) 573389803 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (455062008849275809) 2027816089 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (836883005888882410) 63688764 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_1Join : (word 1433995790 1882521254 801924968 452571603 50069928 252086606 1270999844 1524330113) + (word 643498826 0 0 0 0 0 0 0) * (word 386177301 667045894 1625935520 1150420761 1020583541 573389803 2027816089 63688764) = (word 435504239 391915343 1085821878 1941185980 452010347 815027983 1385686190 1169000618) := by
  exact scalar_horner_cells 643498826 1433995790 1882521254 801924968 452571603 50069928 252086606 1270999844 1524330113 386177301 667045894 1625935520 1150420761 1020583541 573389803 2027816089 63688764 435504239 391915343 1085821878 1941185980 452010347 815027983 1385686190 1169000618
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (248504641255344416) 435504239 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (429243251559641698) 391915343 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1046287599073624488) 1085821878 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (740294409562098189) 1941185980 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (656744310518492794) 452010347 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (368975665322957884) 815027983 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1304897273886411358) 1385686190 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (40983646387721177) 1169000618 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_1 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) (word 484786259 0 0 0 0 0 0 0) = (word 435504239 391915343 1085821878 1941185980 452010347 815027983 1385686190 1169000618) := by
  rw [natural_eval_four (n := 1),SecondEncoder10Double4,SecondEncoder10Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 643498826 0 0 0 0 0 0 0)*b) SecondEncoder10N2_1Even SecondEncoder10N2_1Odd) SecondEncoder10N2_1Join
theorem SecondEncoder10N2_5Even : (word 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055) + (word 484786259 0 0 0 0 0 0 0) * (word 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331) = (word 190168745 2006334657 1221777095 76315712 1008343891 1094593347 1416278042 1278499907) := by
  exact scalar_horner_cells 484786259 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331 190168745 2006334657 1221777095 76315712 1008343891 1094593347 1416278042 1278499907
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (662123574256276197) 190168745 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (245884916787781299) 2006334657 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (356090714455583115) 1221777095 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (612211662582085049) 76315712 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (548556704869015678) 1008343891 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (32636894920983833) 1094593347 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (752738084634110337) 1416278042 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (842790891382896784) 1278499907 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_5Odd : (word 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285) + (word 484786259 0 0 0 0 0 0 0) * (word 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097) = (word 1792969614 61609189 1920323042 1316177960 2019458696 1432184310 1941991294 1513509663) := by
  exact scalar_horner_cells 484786259 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097 1792969614 61609189 1920323042 1316177960 2019458696 1432184310 1941991294 1513509663
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (766419632458878558) 1792969614 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (410686969589660070) 61609189 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (452544606004201483) 1920323042 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (807615682660848586) 1316177960 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (93165629402022718) 2019458696 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (239937771638393267) 1432184310 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (515653262011039661) 1941991294 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1035564580144165408) 1513509663 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_5Join : (word 190168745 2006334657 1221777095 76315712 1008343891 1094593347 1416278042 1278499907) + (word 643498826 0 0 0 0 0 0 0) * (word 1792969614 61609189 1920323042 1316177960 2019458696 1432184310 1941991294 1513509663) = (word 1523371545 2014554262 502029292 963760437 1901062777 1651897148 64148329 1139738071) := by
  exact scalar_horner_cells 643498826 190168745 2006334657 1221777095 76315712 1008343891 1094593347 1416278042 1278499907 1792969614 61609189 1920323042 1316177960 2019458696 1432184310 1941991294 1513509663 1523371545 2014554262 502029292 963760437 1901062777 1651897148 64148329 1139738071
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1153773841852841909) 1523371545 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (39645442798646771) 2014554262 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1235725624289525787) 502029292 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (846958972143390672) 963760437 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1299519301039834787) 1901062777 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (921608923195213407) 1651897148 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1249669119207498886) 64148329 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (973941692558655545) 1139738071 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_5 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) (word 484786259 0 0 0 0 0 0 0) = (word 1523371545 2014554262 502029292 963760437 1901062777 1651897148 64148329 1139738071) := by
  rw [natural_eval_four (n := 1),SecondEncoder10Double4,SecondEncoder10Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 643498826 0 0 0 0 0 0 0)*b) SecondEncoder10N2_5Even SecondEncoder10N2_5Odd) SecondEncoder10N2_5Join
theorem SecondEncoder10N2_9Even : (word 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041) + (word 484786259 0 0 0 0 0 0 0) * (word 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747) = (word 604106645 1359317993 1459385996 42232151 1387434444 1611869321 1671401287 607851909) := by
  exact scalar_horner_cells 484786259 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747 604106645 1359317993 1459385996 42232151 1387434444 1611869321 1671401287 607851909
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (445684962098882396) 604106645 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (242209192936246261) 1359317993 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (938741371444809201) 1459385996 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (327684267744957217) 42232151 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (523931950502104866) 1387434444 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (278043733115244015) 1611869321 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (632023384084235121) 1671401287 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (761973831170846514) 607851909 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_9Odd : (word 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742) + (word 484786259 0 0 0 0 0 0 0) * (word 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285) = (word 1670757458 566436253 1169926042 328097398 139854027 719987017 1104265220 1637940729) := by
  exact scalar_horner_cells 484786259 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285 1670757458 566436253 1169926042 328097398 139854027 719987017 1104265220 1637940729
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (907778737685369963) 1670757458 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (826916216958323143) 566436253 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (161061721371524618) 1169926042 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (126386025056196511) 328097398 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (959833847131928882) 139854027 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (623543436214769250) 719987017 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (988875098383408817) 1104265220 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (866629749077915557) 1637940729 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_9Join : (word 604106645 1359317993 1459385996 42232151 1387434444 1611869321 1671401287 607851909) + (word 643498826 0 0 0 0 0 0 0) * (word 1670757458 566436253 1169926042 328097398 139854027 719987017 1104265220 1637940729) = (word 1769773108 666831326 919929350 1922385205 708420370 1039379475 1285959232 444768476) := by
  exact scalar_horner_cells 643498826 604106645 1359317993 1459385996 42232151 1387434444 1611869321 1671401287 607851909 1670757458 566436253 1169926042 328097398 139854027 719987017 1104265220 1637940729 1769773108 666831326 919929350 1922385205 708420370 1039379475 1285959232 444768476
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1075130463357850953) 1769773108 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (364501065168656971) 666831326 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (752846035993212688) 919929350 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (211130290468886899) 1922385205 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (89995903573306746) 708420370 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (463310801786611363) 1039379475 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (710593374334033007) 1285959232 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1054012936776936063) 444768476 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_9 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) (word 484786259 0 0 0 0 0 0 0) = (word 1769773108 666831326 919929350 1922385205 708420370 1039379475 1285959232 444768476) := by
  rw [natural_eval_four (n := 1),SecondEncoder10Double4,SecondEncoder10Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 643498826 0 0 0 0 0 0 0)*b) SecondEncoder10N2_9Even SecondEncoder10N2_9Odd) SecondEncoder10N2_9Join
theorem SecondEncoder10N2_13Even : (word 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509) + (word 484786259 0 0 0 0 0 0 0) * (word 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963) = (word 1053838306 606538501 1869288737 1458534931 714233299 1482859073 235202365 1678463838) := by
  exact scalar_horner_cells 484786259 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963 1053838306 606538501 1869288737 1458534931 714233299 1482859073 235202365 1678463838
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (949300707045350389) 1053838306 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (889316549124952484) 606538501 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (807447827302175255) 1869288737 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (918521419190566233) 1458534931 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (919305580689901239) 714233299 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (321185816166037673) 1482859073 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (157273340240160947) 235202365 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (787678758376998926) 1678463838 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_13Odd : (word 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964) + (word 484786259 0 0 0 0 0 0 0) * (word 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140) = (word 152857815 949205046 736521854 1337170927 1825040708 708708015 363014425 1073173658) := by
  exact scalar_horner_cells 484786259 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140 152857815 949205046 736521854 1337170927 1825040708 708708015 363014425 1073173658
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (184192333288286448) 152857815 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (274129964980758710) 949205046 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (575189133214840718) 736521854 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (539991217563680162) 1337170927 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (992585626576169608) 1825040708 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (574711648788051017) 708708015 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (115784357887374996) 363014425 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (547140991371946224) 1073173658 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_13Join : (word 1053838306 606538501 1869288737 1458534931 714233299 1482859073 235202365 1678463838) + (word 643498826 0 0 0 0 0 0 0) * (word 152857815 949205046 736521854 1337170927 1825040708 708708015 363014425 1073173658) = (word 1400254921 1244201418 1531191118 2072336433 400310695 792858882 285795896 1232109179) := by
  exact scalar_horner_cells 643498826 1053838306 606538501 1869288737 1458534931 714233299 1482859073 235202365 1678463838 152857815 949205046 736521854 1337170927 1825040708 708708015 363014425 1073173658 1400254921 1244201418 1531191118 2072336433 400310695 792858882 285795896 1232109179
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (98363825551263496) 1400254921 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (610812333340814497) 1244201418 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (473950950241632141) 1531191118 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (860467923144366633) 2072336433 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1174411553714442107) 400310695 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (456052777112149463) 792858882 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (233599356543767415) 285795896 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (690585990695589346) 1232109179 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_13 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) (word 484786259 0 0 0 0 0 0 0) = (word 1400254921 1244201418 1531191118 2072336433 400310695 792858882 285795896 1232109179) := by
  rw [natural_eval_four (n := 1),SecondEncoder10Double4,SecondEncoder10Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 643498826 0 0 0 0 0 0 0)*b) SecondEncoder10N2_13Even SecondEncoder10N2_13Odd) SecondEncoder10N2_13Join
theorem SecondEncoder10N1_1Even : (word 435504239 391915343 1085821878 1941185980 452010347 815027983 1385686190 1169000618) + (word 704211845 0 0 0 0 0 0 0) * (word 1523371545 2014554262 502029292 963760437 1901062777 1651897148 64148329 1139738071) = (word 1972917022 1481619032 1431027121 1789551090 1984948999 1982557516 1625200712 733109830) := by
  exact scalar_horner_cells 704211845 435504239 391915343 1085821878 1941185980 452010347 815027983 1385686190 1169000618 1523371545 2014554262 502029292 963760437 1901062777 1651897148 64148329 1139738071 1972917022 1481619032 1431027121 1789551090 1984948999 1982557516 1625200712 733109830
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1072776286760454764) 1972917022 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1418672974087548733) 1481619032 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (353534975049185618) 1431027121 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (678691517418962245) 1789551090 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1338750926104003912) 1984948999 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1163285539158346043) 1982557516 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (45174014504443195) 1625200712 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (802617050964651613) 733109830 2147483647).mpr (by norm_num))
theorem SecondEncoder10N1_1Odd : (word 1769773108 666831326 919929350 1922385205 708420370 1039379475 1285959232 444768476) + (word 704211845 0 0 0 0 0 0 0) * (word 1400254921 1244201418 1531191118 2072336433 400310695 792858882 285795896 1232109179) = (word 1704130204 43518580 689604802 602077458 1096456031 1423153095 1217215669 394912461) := by
  exact scalar_horner_cells 704211845 1769773108 666831326 919929350 1922385205 708420370 1039379475 1285959232 444768476 1400254921 1244201418 1531191118 2072336433 400310695 792858882 285795896 1232109179 1704130204 43518580 689604802 602077458 1096456031 1423153095 1217215669 394912461
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (986076103157512353) 1704130204 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (876181376788227536) 43518580 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1078282923174322060) 689604802 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1459363864866034090) 602077458 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (281903533807602645) 1096456031 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (558340617157236765) 1423153095 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (201260856501547352) 1217215669 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (867665878629793731) 394912461 2147483647).mpr (by norm_num))
theorem SecondEncoder10N1_1Join : (word 1972917022 1481619032 1431027121 1789551090 1984948999 1982557516 1625200712 733109830) + (word 2068595708 0 0 0 0 0 0 0) * (word 1704130204 43518580 689604802 602077458 1096456031 1423153095 1217215669 394912461) = (word 1962256094 161874491 879042474 1597031125 1430439809 1425524922 90745904 1481756002) := by
  exact scalar_horner_cells 2068595708 1972917022 1481619032 1431027121 1789551090 1984948999 1982557516 1625200712 733109830 1704130204 43518580 689604802 602077458 1096456031 1423153095 1217215669 394912461 1962256094 161874491 879042474 1597031125 1430439809 1425524922 90745904 1481756002
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3525156427840481454) 1962256094 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (90022349287873672) 161874491 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1426513535064416937) 879042474 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1245454847291901354) 1597031125 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2268124241722263947) 1430439809 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2943928386126473776) 1425524922 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2517927110228949364) 90745904 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (816914222593427218) 1481756002 2147483647).mpr (by norm_num))
theorem SecondEncoder10N1_1 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) (word 704211845 0 0 0 0 0 0 0) = (word 1962256094 161874491 879042474 1597031125 1430439809 1425524922 90745904 1481756002) := by
  rw [natural_eval_four (n := 4),SecondEncoder10Double2,SecondEncoder10Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+0) = 1+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder10N2_1]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+1) = 5+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder10N2_5]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+2) = 9+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder10N2_9]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+3) = 13+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder10N2_13]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2068595708 0 0 0 0 0 0 0)*b) SecondEncoder10N1_1Even SecondEncoder10N1_1Odd) SecondEncoder10N1_1Join
theorem SecondEncoder10N2_2Even : (word 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473) + (word 484786259 0 0 0 0 0 0 0) * (word 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432) = (word 1917257175 1146125440 239943879 607951789 913087057 1299507714 2077848978 2025658112) := by
  exact scalar_horner_cells 484786259 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432 1917257175 1146125440 239943879 607951789 913087057 1299507714 2077848978 2025658112
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (587402163806357384) 1917257175 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (973013638179639041) 1146125440 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (965098149989568888) 239943879 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (860092848628647910) 607951789 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (85288669015873314) 913087057 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (624143420102941630) 1299507714 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (311053896572684757) 2077848978 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (514689054822105361) 2025658112 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_2Odd : (word 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874) + (word 484786259 0 0 0 0 0 0 0) * (word 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147) = (word 1712003205 149078465 1573824390 848488826 873893322 1835986847 2562495 2132795274) := by
  exact scalar_horner_cells 484786259 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147 1712003205 149078465 1573824390 848488826 873893322 1835986847 2562495 2132795274
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (838501647566319337) 1712003205 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (957930229589622993) 149078465 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (226421664324637931) 1573824390 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (901936539813692536) 848488826 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (345510850305428791) 873893322 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (439955290129489309) 1835986847 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (311243841573459071) 2562495 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (624845929409155947) 2132795274 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_2Join : (word 1917257175 1146125440 239943879 607951789 913087057 1299507714 2077848978 2025658112) + (word 643498826 0 0 0 0 0 0 0) * (word 1712003205 149078465 1573824390 848488826 873893322 1835986847 2562495 2132795274) = (word 648054036 107373632 616451219 620108288 2063904812 614779338 2103761722 800599343) := by
  exact scalar_horner_cells 643498826 1917257175 1146125440 239943879 607951789 913087057 1299507714 2077848978 2025658112 1712003205 149078465 1573824390 848488826 873893322 1835986847 2562495 2132795274 648054036 107373632 616451219 620108288 2063904812 614779338 2103761722 800599343
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1101672054442994505) 648054036 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (95931818355507530) 107373632 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1012754147535110019) 616451219 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (546001564013070065) 620108288 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (562349327669327029) 2063904812 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1181455381895449336) 614779338 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1648964601979848) 2103761722 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1372451256943006436) 800599343 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_2 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) (word 484786259 0 0 0 0 0 0 0) = (word 648054036 107373632 616451219 620108288 2063904812 614779338 2103761722 800599343) := by
  rw [natural_eval_four (n := 1),SecondEncoder10Double4,SecondEncoder10Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 643498826 0 0 0 0 0 0 0)*b) SecondEncoder10N2_2Even SecondEncoder10N2_2Odd) SecondEncoder10N2_2Join
theorem SecondEncoder10N2_6Even : (word 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071) + (word 484786259 0 0 0 0 0 0 0) * (word 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243) = (word 2101743759 1955298024 229948369 1792054418 522540184 1126150316 1209916187 1590197452) := by
  exact scalar_horner_cells 484786259 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243 2101743759 1955298024 229948369 1792054418 522540184 1126150316 1209916187 1590197452
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (678892120621072125) 2101743759 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (204911873644789346) 1955298024 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (847492000473084121) 229948369 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (50056565703370806) 1792054418 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (51902580031523418) 522540184 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (571859696432996850) 1126150316 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (534845981909683183) 1209916187 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (389982061222789008) 1590197452 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_6Odd : (word 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363) + (word 484786259 0 0 0 0 0 0 0) * (word 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641) = (word 1221016729 2072703388 1181238793 1164354012 1632053788 2097687193 1191697157 523233121) := by
  exact scalar_horner_cells 484786259 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641 1221016729 2072703388 1181238793 1164354012 1632053788 2097687193 1191697157 523233121
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (982475230012396689) 1221016729 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (654328105273502137) 2072703388 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (313330629921336561) 1181238793 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (92829296100575835) 1164354012 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (653161323280346262) 1632053788 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (968538025512815154) 2097687193 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1030184766066914265) 1191697157 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (746915349335949382) 523233121 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_6Join : (word 2101743759 1955298024 229948369 1792054418 522540184 1126150316 1209916187 1590197452) + (word 643498826 0 0 0 0 0 0 0) * (word 1221016729 2072703388 1181238793 1164354012 1632053788 2097687193 1191697157 523233121) = (word 851789131 2063809967 1895242278 1952498423 1347428424 2144739216 369364988 556459875) := by
  exact scalar_horner_cells 643498826 2101743759 1955298024 229948369 1792054418 522540184 1126150316 1209916187 1590197452 1221016729 2072703388 1181238793 1164354012 1632053788 2097687193 1191697157 523233121 851789131 2063809967 1895242278 1952498423 1347428424 2144739216 369364988 556459875
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (785722833739603913) 851789131 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1333782198779520512) 2063809967 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (760125776751105387) 1895242278 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (749260441562444330) 1952498423 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1050224697069393072) 1347428424 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1349859247136885734) 2144739216 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (766855722686953869) 369364988 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (336699900678013398) 556459875 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_6 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) (word 484786259 0 0 0 0 0 0 0) = (word 851789131 2063809967 1895242278 1952498423 1347428424 2144739216 369364988 556459875) := by
  rw [natural_eval_four (n := 1),SecondEncoder10Double4,SecondEncoder10Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 643498826 0 0 0 0 0 0 0)*b) SecondEncoder10N2_6Even SecondEncoder10N2_6Odd) SecondEncoder10N2_6Join
theorem SecondEncoder10N2_10Even : (word 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547) + (word 484786259 0 0 0 0 0 0 0) * (word 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058) = (word 86058759 2024099027 8552978 1823058441 725586306 2132629340 420418832 514243596) := by
  exact scalar_horner_cells 484786259 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058 86058759 2024099027 8552978 1823058441 725586306 2132629340 420418832 514243596
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (522381760212854820) 86058759 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (904336813526325695) 2024099027 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (784234321786318886) 8552978 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (91804283487214341) 1823058441 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (667898242070338991) 725586306 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (648987609856082375) 2132629340 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (110239823603681278) 420418832 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (699977575916181569) 514243596 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_10Odd : (word 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010) + (word 484786259 0 0 0 0 0 0 0) * (word 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762) = (word 1663184129 1958173274 996759371 1335206121 57924643 613035514 1972406389 1695967522) := by
  exact scalar_horner_cells 484786259 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762 1663184129 1958173274 996759371 1335206121 57924643 613035514 1972406389 1695967522
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (447108122045663250) 1663184129 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (642337823489475753) 1958173274 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (605912436835881726) 996759371 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (438400863655598691) 1335206121 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1024772977293682931) 57924643 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (630251500711180589) 613035514 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (48486912104072008) 1972406389 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (983628296061800368) 1695967522 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_10Join : (word 86058759 2024099027 8552978 1823058441 725586306 2132629340 420418832 514243596) + (word 643498826 0 0 0 0 0 0 0) * (word 1663184129 1958173274 996759371 1335206121 57924643 613035514 1972406389 1695967522) = (word 1452854917 2024531204 611459861 259582613 2043377263 745115764 1229022763 599592350) := by
  exact scalar_horner_cells 643498826 86058759 2024099027 8552978 1823058441 725586306 2132629340 420418832 514243596 1663184129 1958173274 996759371 1335206121 57924643 613035514 1972406389 1695967522 1452854917 2024531204 611459861 259582613 2043377263 745115764 1229022763 599592350
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1070257034519391313) 1452854917 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1260082204947675351) 2024531204 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (641413485051551424) 611459861 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (859203573154572387) 259582613 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (37274440492555424) 2043377263 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (394487635687935904) 745115764 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1269241196136818146) 1229022763 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1091353109855372768) 599592350 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_10 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) (word 484786259 0 0 0 0 0 0 0) = (word 1452854917 2024531204 611459861 259582613 2043377263 745115764 1229022763 599592350) := by
  rw [natural_eval_four (n := 1),SecondEncoder10Double4,SecondEncoder10Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 643498826 0 0 0 0 0 0 0)*b) SecondEncoder10N2_10Even SecondEncoder10N2_10Odd) SecondEncoder10N2_10Join
theorem SecondEncoder10N2_14Even : (word 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597) + (word 484786259 0 0 0 0 0 0 0) * (word 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208) = (word 172912943 2083285221 1051357847 2018363532 1829859707 1513148984 804835502 941987778) := by
  exact scalar_horner_cells 484786259 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208 172912943 2083285221 1051357847 2018363532 1829859707 1513148984 804835502 941987778
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (486970671936196273) 172912943 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (495741046453040432) 2083285221 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (758996549548733417) 1051357847 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (694523873047536892) 2018363532 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (706433149297880850) 1829859707 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (76850774722659194) 1513148984 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (782077890371244361) 804835502 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (473522835902497469) 941987778 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_14Odd : (word 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824) + (word 484786259 0 0 0 0 0 0 0) * (word 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825) = (word 1399039029 500036216 1620504660 624405796 1597383564 2067804865 1834316108 1459593812) := by
  exact scalar_horner_cells 484786259 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825 1399039029 500036216 1620504660 624405796 1597383564 2067804865 1834316108 1459593812
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (414465930112970515) 1399039029 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (456215384281077637) 500036216 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (495956311898518798) 1620504660 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (679858424507858399) 624405796 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (513960950063315463) 1597383564 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (465693431626415959) 2067804865 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (746854740068579441) 1834316108 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (897376124824675499) 1459593812 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_14Join : (word 172912943 2083285221 1051357847 2018363532 1829859707 1513148984 804835502 941987778) + (word 643498826 0 0 0 0 0 0 0) * (word 1399039029 500036216 1620504660 624405796 1597383564 2067804865 1834316108 1459593812) = (word 635201340 220347584 1911186434 1348484837 476979569 283210467 2043056086 585056309) := by
  exact scalar_horner_cells 643498826 172912943 2083285221 1051357847 2018363532 1829859707 1513148984 804835502 941987778 1399039029 500036216 1620504660 624405796 1597383564 2067804865 1834316108 1459593812 635201340 220347584 1911186434 1348484837 476979569 283210467 2043056086 585056309
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (900279972862592897) 635201340 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (321772720036767637) 220347584 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1042792847288887007) 1911186434 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (401804398691959028) 1348484837 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1027914449935555571) 476979569 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1330630004537737474) 283210467 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1180380262815724710) 2043056086 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (939246905400852490) 585056309 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_14 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) (word 484786259 0 0 0 0 0 0 0) = (word 635201340 220347584 1911186434 1348484837 476979569 283210467 2043056086 585056309) := by
  rw [natural_eval_four (n := 1),SecondEncoder10Double4,SecondEncoder10Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 643498826 0 0 0 0 0 0 0)*b) SecondEncoder10N2_14Even SecondEncoder10N2_14Odd) SecondEncoder10N2_14Join
theorem SecondEncoder10N1_2Even : (word 648054036 107373632 616451219 620108288 2063904812 614779338 2103761722 800599343) + (word 704211845 0 0 0 0 0 0 0) * (word 851789131 2063809967 1895242278 1952498423 1347428424 2144739216 369364988 556459875) = (word 1957493923 2020299407 1192102470 1679910339 981579585 2064650145 260288683 1323574286) := by
  exact scalar_horner_cells 704211845 648054036 107373632 616451219 620108288 2063904812 614779338 2103761722 800599343 851789131 2063809967 1895242278 1952498423 1347428424 2144739216 369364988 556459875 1957493923 2020299407 1192102470 1679910339 981579585 2064650145 260288683 1323574286
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (599839996140510731) 1957493923 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1453359424697832747) 2020299407 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1334652061928834129) 1192102470 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1374972517440528723) 1679910339 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (948875058534387092) 981579585 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1510350760957992858) 2064650145 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (260111201781644582) 260288683 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (391865636042818718) 1323574286 2147483647).mpr (by norm_num))
theorem SecondEncoder10N1_2Odd : (word 1452854917 2024531204 611459861 259582613 2043377263 745115764 1229022763 599592350) + (word 704211845 0 0 0 0 0 0 0) * (word 635201340 220347584 1911186434 1348484837 476979569 283210467 2043056086 585056309) = (word 856089681 1978155996 139590607 2145108337 1882766841 1273183471 1620932346 227280462) := by
  exact scalar_horner_cells 704211845 1452854917 2024531204 611459861 259582613 2043377263 745115764 1229022763 599592350 635201340 220347584 1911186434 1348484837 476979569 283210467 2043056086 585056309 856089681 1978155996 139590607 2145108337 1882766841 1273183471 1620932346 227280462
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (447316309040727217) 856089681 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (155171380694463684) 1978155996 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1345880125437570591) 139590607 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (949618995277876878) 2145108337 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (335894664356172068) 1882766841 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (199440166234497379) 1273183471 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1438744296989561433) 1620932346 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (412003583389372455) 227280462 2147483647).mpr (by norm_num))
theorem SecondEncoder10N1_2Join : (word 1957493923 2020299407 1192102470 1679910339 981579585 2064650145 260288683 1323574286) + (word 2068595708 0 0 0 0 0 0 0) * (word 856089681 1978155996 139590607 2145108337 1882766841 1273183471 1620932346 227280462) = (word 1634334199 498345182 723571740 2009710150 18499383 1556097966 770776551 815096635) := by
  exact scalar_horner_cells 2068595708 1957493923 2020299407 1192102470 1679910339 981579585 2064650145 260288683 1323574286 856089681 1978155996 139590607 2145108337 1882766841 1273183471 1620932346 227280462 1634334199 498345182 723571740 2009710150 18499383 1556097966 770776551 815096635
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1770903441737183071) 1634334199 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4092005005100364575) 498345182 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (288756531709417226) 723571740 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4437361900793127935) 2009710150 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3894683407438898013) 18499383 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2633701865671792613) 1556097966 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3353053694154259651) 770776551 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (470151389529031382) 815096635 2147483647).mpr (by norm_num))
theorem SecondEncoder10N1_2 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) (word 704211845 0 0 0 0 0 0 0) = (word 1634334199 498345182 723571740 2009710150 18499383 1556097966 770776551 815096635) := by
  rw [natural_eval_four (n := 4),SecondEncoder10Double2,SecondEncoder10Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+0) = 2+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder10N2_2]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+1) = 6+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder10N2_6]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+2) = 10+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder10N2_10]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+3) = 14+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder10N2_14]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2068595708 0 0 0 0 0 0 0)*b) SecondEncoder10N1_2Even SecondEncoder10N1_2Odd) SecondEncoder10N1_2Join
theorem SecondEncoder10N2_3Even : (word 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197) + (word 484786259 0 0 0 0 0 0 0) * (word 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545) = (word 270647358 1175073665 1817963069 1733693985 147241960 1122769397 867068104 340720576) := by
  exact scalar_horner_cells 484786259 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545 270647358 1175073665 1817963069 1733693985 147241960 1122769397 867068104 340720576
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (366512056506353330) 270647358 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (915670857704011755) 1175073665 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (956277403289724871) 1817963069 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1003787216867670994) 1733693985 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (322905397328370281) 147241960 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (694961355373025950) 1122769397 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (520106504217351312) 867068104 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (469156045416656352) 340720576 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_3Odd : (word 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592) + (word 484786259 0 0 0 0 0 0 0) * (word 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735) = (word 1270072516 840825527 975119484 1348719027 22956175 2059053821 1694681238 117840718) := by
  exact scalar_horner_cells 484786259 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735 1270072516 840825527 975119484 1348719027 22956175 2059053821 1694681238 117840718
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (597950506196472610) 1270072516 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (373440719790048769) 840825527 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (143681592708184369) 975119484 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (63367255167177046) 1348719027 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (788312242922519793) 22956175 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (86932927523387627) 2059053821 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (488047267139747784) 1694681238 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (881367955744463957) 117840718 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_3Join : (word 270647358 1175073665 1817963069 1733693985 147241960 1122769397 867068104 340720576) + (word 643498826 0 0 0 0 0 0 0) * (word 1270072516 840825527 975119484 1348719027 22956175 2059053821 1694681238 117840718) = (word 767696656 1958107759 138968205 73241641 236935385 1738026167 510446660 2033817836) := by
  exact scalar_horner_cells 643498826 270647358 1175073665 1817963069 1733693985 147241960 1122769397 867068104 340720576 1270072516 840825527 975119484 1348719027 22956175 2059053821 1694681238 117840718 767696656 1958107759 138968205 73241641 236935385 1738026167 510446660 2033817836
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (817290173251513574) 767696656 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (541070240670404967) 1958107759 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (627488244981688853) 138968205 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (867899112212056287) 73241641 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (14772271809192510) 236935385 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1324998717607083543) 1738026167 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1090525387964294692) 510446660 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (75830364028717644) 2033817836 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_3 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) (word 484786259 0 0 0 0 0 0 0) = (word 767696656 1958107759 138968205 73241641 236935385 1738026167 510446660 2033817836) := by
  rw [natural_eval_four (n := 1),SecondEncoder10Double4,SecondEncoder10Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 643498826 0 0 0 0 0 0 0)*b) SecondEncoder10N2_3Even SecondEncoder10N2_3Odd) SecondEncoder10N2_3Join
theorem SecondEncoder10N2_7Even : (word 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856) + (word 484786259 0 0 0 0 0 0 0) * (word 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086) = (word 221644765 757694014 237788441 243196573 1970305515 626808280 29210220 1749399981) := by
  exact scalar_horner_cells 484786259 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086 221644765 757694014 237788441 243196573 1970305515 626808280 29210220 1749399981
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (655961142329419135) 221644765 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (354792560126888534) 757694014 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (32558605400343895) 237788441 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (785286301245183783) 243196573 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (114540070962372287) 1970305515 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (612546447243210329) 626808280 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (403780709393149335) 29210220 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (372963079533341130) 1749399981 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_7Odd : (word 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752) + (word 484786259 0 0 0 0 0 0 0) * (word 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067) = (word 1512438046 1716165433 251270075 557039503 119013662 1849629545 256437566 1527088547) := by
  exact scalar_horner_cells 484786259 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067 1512438046 1716165433 251270075 557039503 119013662 1849629545 256437566 1527088547
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (437802849766683232) 1512438046 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (695270823392340215) 1716165433 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (977507860996454218) 251270075 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (276584761735413455) 557039503 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (455344014492997422) 119013662 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (358361432079518660) 1849629545 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (447855483602778333) 256437566 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (441845865703933105) 1527088547 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_7Join : (word 221644765 757694014 237788441 243196573 1970305515 626808280 29210220 1749399981) + (word 643498826 0 0 0 0 0 0 0) * (word 1512438046 1716165433 251270075 557039503 119013662 1849629545 256437566 1527088547) = (word 717800398 1618340216 447161903 511371126 640569900 910728456 1429768451 380018620) := by
  exact scalar_horner_cells 643498826 221644765 757694014 237788441 243196573 1970305515 626808280 29210220 1749399981 1512438046 1716165433 251270075 557039503 119013662 1849629545 256437566 1527088547 717800398 1618340216 447161903 511371126 640569900 910728456 1429768451 380018620
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (973252107220378761) 717800398 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1104350442114975672) 1618340216 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (161691998509220391) 447161903 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (358454266459320051) 511371126 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (76585153745266327) 640569900 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1190234441369222450) 910728456 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (165017272692507736) 1429768451 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (982679688941945803) 380018620 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_7 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) (word 484786259 0 0 0 0 0 0 0) = (word 717800398 1618340216 447161903 511371126 640569900 910728456 1429768451 380018620) := by
  rw [natural_eval_four (n := 1),SecondEncoder10Double4,SecondEncoder10Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 643498826 0 0 0 0 0 0 0)*b) SecondEncoder10N2_7Even SecondEncoder10N2_7Odd) SecondEncoder10N2_7Join
theorem SecondEncoder10N2_11Even : (word 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563) + (word 484786259 0 0 0 0 0 0 0) * (word 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138) = (word 163371684 376285240 990017519 141224547 1158543214 90223839 898434511 1293156240) := by
  exact scalar_horner_cells 484786259 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138 163371684 376285240 990017519 141224547 1158543214 90223839 898434511 1293156240
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (649595405888467835) 163371684 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (520579888579262187) 376285240 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (252479756447022575) 990017519 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (926397745792841396) 141224547 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (290314220145158385) 1158543214 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (603122270556341210) 90223839 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (979287855004042132) 898434511 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (987537310749499305) 1293156240 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_11Odd : (word 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091) + (word 484786259 0 0 0 0 0 0 0) * (word 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183) = (word 1155226894 964023503 2014065258 1437437204 986543560 1843898402 2100052494 1557154888) := by
  exact scalar_horner_cells 484786259 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183 1155226894 964023503 2014065258 1437437204 986543560 1843898402 2100052494 1557154888
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (675094604082480928) 1155226894 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (224425843952922772) 964023503 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (175947524805886908) 2014065258 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (817754762680929749) 1437437204 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (38686450735813514) 986543560 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (878531007018783115) 1843898402 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (212271776989182450) 2100052494 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (63706821932327488) 1557154888 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_11Join : (word 163371684 376285240 990017519 141224547 1158543214 90223839 898434511 1293156240) + (word 643498826 0 0 0 0 0 0 0) * (word 1155226894 964023503 2014065258 1437437204 986543560 1843898402 2100052494 1557154888) = (word 1071185929 80244603 1590117196 218455971 1284123082 1918148641 496659494 2073475454) := by
  exact scalar_horner_cells 643498826 163371684 376285240 990017519 141224547 1158543214 90223839 898434511 1293156240 1155226894 964023503 2014065258 1437437204 986543560 1843898402 2100052494 1557154888 1071185929 80244603 1590117196 218455971 1284123082 1918148641 496659494 2073475454
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (743387150215998128) 1071185929 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (620347992793192718) 80244603 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1296048630000404627) 1590117196 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (924989153363947051) 218455971 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (634839623816403774) 1284123082 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1186546457040499891) 1918148641 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1351381315325806555) 496659494 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1002027343621317728) 2073475454 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_11 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) (word 484786259 0 0 0 0 0 0 0) = (word 1071185929 80244603 1590117196 218455971 1284123082 1918148641 496659494 2073475454) := by
  rw [natural_eval_four (n := 1),SecondEncoder10Double4,SecondEncoder10Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 643498826 0 0 0 0 0 0 0)*b) SecondEncoder10N2_11Even SecondEncoder10N2_11Odd) SecondEncoder10N2_11Join
theorem SecondEncoder10N2_15Even : (word 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518) + (word 484786259 0 0 0 0 0 0 0) * (word 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376) = (word 268098330 1721783422 1465189367 368877218 1586086675 986856579 489388485 481896732) := by
  exact scalar_horner_cells 484786259 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376 268098330 1721783422 1465189367 368877218 1586086675 986856579 489388485 481896732
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (859764742852303909) 268098330 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (897413637331210905) 1721783422 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (787734148209431526) 1465189367 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (440999481110896960) 368877218 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1009227999683724298) 1586086675 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (508962861653022326) 986856579 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (709983327120440735) 489388485 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (45737343418903902) 481896732 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_15Odd : (word 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715) + (word 484786259 0 0 0 0 0 0 0) * (word 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641) = (word 435821662 1102932302 1374281103 440765931 1451438129 882561729 463396538 1435089718) := by
  exact scalar_horner_cells 484786259 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641 435821662 1102932302 1374281103 440765931 1451438129 882561729 463396538 1435089718
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (15623815846107344) 435821662 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (994966517351169985) 1102932302 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (762634627687843137) 1374281103 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (928612491074690467) 440765931 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (154120509045086367) 1451438129 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (106348961654582047) 882561729 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (569755254137979893) 463396538 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (556390955420767734) 1435089718 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_15Join : (word 268098330 1721783422 1465189367 368877218 1586086675 986856579 489388485 481896732) + (word 643498826 0 0 0 0 0 0 0) * (word 435821662 1102932302 1374281103 440765931 1451438129 882561729 463396538 1435089718) = (word 298770733 906602663 1458071666 1529461201 1801304585 1617545546 1176033104 495885930) := by
  exact scalar_horner_cells 643498826 268098330 1721783422 1465189367 368877218 1586086675 986856579 489388485 481896732 435821662 1102932302 1374281103 440765931 1451438129 882561729 463396538 1435089718 298770733 906602663 1458071666 1529461201 1801304585 1617545546 1176033104 495885930
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (280450728110467142) 298770733 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (709735643216260874) 906602663 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (884348277839674445) 1458071666 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (283632359508174224) 1529461201 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (933998733609223229) 1801304585 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (567927437470886733) 1617545546 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (298195128664852873) 1176033104 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (923478549219567800) 495885930 2147483647).mpr (by norm_num))
theorem SecondEncoder10N2_15 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) (word 484786259 0 0 0 0 0 0 0) = (word 298770733 906602663 1458071666 1529461201 1801304585 1617545546 1176033104 495885930) := by
  rw [natural_eval_four (n := 1),SecondEncoder10Double4,SecondEncoder10Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 643498826 0 0 0 0 0 0 0)*b) SecondEncoder10N2_15Even SecondEncoder10N2_15Odd) SecondEncoder10N2_15Join
theorem SecondEncoder10N1_3Even : (word 767696656 1958107759 138968205 73241641 236935385 1738026167 510446660 2033817836) + (word 704211845 0 0 0 0 0 0 0) * (word 717800398 1618340216 447161903 511371126 640569900 910728456 1429768451 380018620) = (word 1363976267 1206356215 1904832958 1253763403 1171892789 193536775 1626171206 1675078636) := by
  exact scalar_horner_cells 704211845 767696656 1958107759 138968205 73241641 236935385 1738026167 510446660 2033817836 717800398 1618340216 447161903 511371126 640569900 910728456 1429768451 380018620 1363976267 1206356215 1904832958 1253763403 1171892789 193536775 1626171206 1675078636
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (505483543385010966) 1363976267 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1139654351305166279) 1206356215 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (314896708864309240) 1904832958 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (360113604193429111) 1253763403 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (451096911367400885) 1171892789 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (641345768031787487) 193536775 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1006859879311948755) 1626171206 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (267613615558371736) 1675078636 2147483647).mpr (by norm_num))
theorem SecondEncoder10N1_3Odd : (word 1071185929 80244603 1590117196 218455971 1284123082 1918148641 496659494 2073475454) + (word 704211845 0 0 0 0 0 0 0) * (word 298770733 906602663 1458071666 1529461201 1801304585 1617545546 1176033104 495885930) = (word 940425970 2087862129 512685847 764102012 1207160722 50586324 1045251298 196123539) := by
  exact scalar_horner_cells 704211845 1071185929 80244603 1590117196 218455971 1284123082 1918148641 496659494 2073475454 298770733 906602663 1458071666 1529461201 1801304585 1617545546 1176033104 495885930 940425970 2087862129 512685847 764102012 1207160722 50586324 1045251298 196123539
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (210397890189118314) 940425970 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (638440334073387838) 2087862129 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1026791339646200966) 512685847 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1077064694430581816) 764102012 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1268500026493932407) 1207160722 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1139094735238341011) 50586324 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (828176442445576374) 1045251298 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (349208747748316304) 196123539 2147483647).mpr (by norm_num))
theorem SecondEncoder10N1_3Join : (word 1363976267 1206356215 1904832958 1253763403 1171892789 193536775 1626171206 1675078636) + (word 2068595708 0 0 0 0 0 0 0) * (word 940425970 2087862129 512685847 764102012 1207160722 50586324 1045251298 196123539) = (word 1957985225 1197768217 1983072240 1941027586 1943297118 1032941463 857717480 2051995185) := by
  exact scalar_horner_cells 2068595708 1363976267 1206356215 1904832958 1253763403 1171892789 193536775 1626171206 1675078636 940425970 2087862129 512685847 764102012 1207160722 50586324 1045251298 196123539 1957985225 1197768217 1983072240 1941027586 1943297118 1032941463 857717480 2051995185
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1945361126597713027) 1957985225 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4318942640151498547) 1197768217 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1060539744561377634) 1983072240 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1580618143751127899) 1941027586 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2497127489567273965) 1943297118 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (104642652903434167) 1032941463 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2162202350450400190) 857717480 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (405700312688249248) 2051995185 2147483647).mpr (by norm_num))
theorem SecondEncoder10N1_3 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) (word 704211845 0 0 0 0 0 0 0) = (word 1957985225 1197768217 1983072240 1941027586 1943297118 1032941463 857717480 2051995185) := by
  rw [natural_eval_four (n := 4),SecondEncoder10Double2,SecondEncoder10Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+0) = 3+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder10N2_3]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+1) = 7+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder10N2_7]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+2) = 11+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder10N2_11]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+3) = 15+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder10N2_15]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2068595708 0 0 0 0 0 0 0)*b) SecondEncoder10N1_3Even SecondEncoder10N1_3Odd) SecondEncoder10N1_3Join
theorem SecondEncoder10N0_0Even : (word 819873763 745793737 1995596143 386503841 405001744 1441458385 1319934910 433542109) + (word 54458124 0 0 0 0 0 0 0) * (word 1962256094 161874491 879042474 1597031125 1430439809 1425524922 90745904 1481756002) = (word 924686062 132879267 666699841 1246638469 1546266800 828858945 1366956843 282058587) := by
  exact scalar_horner_cells 54458124 819873763 745793737 1995596143 386503841 405001744 1441458385 1319934910 433542109 1962256094 161874491 879042474 1597031125 1430439809 1425524922 90745904 1481756002 924686062 132879267 666699841 1246638469 1546266800 828858945 1366956843 282058587
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (106860786506681419) 924686062 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (8815381849108621) 132879267 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (47871006045954919) 666699841 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (86971319423613341) 1246638469 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (77899068898060060) 1546266800 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (77631414408824713) 828858945 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4941853012459006) 1366956843 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (80693652528202357) 282058587 2147483647).mpr (by norm_num))
theorem SecondEncoder10N0_0Odd : (word 1634334199 498345182 723571740 2009710150 18499383 1556097966 770776551 815096635) + (word 54458124 0 0 0 0 0 0 0) * (word 1957985225 1197768217 1983072240 1941027586 1943297118 1032941463 857717480 2051995185) = (word 1441945077 1123133046 1863326724 855147555 1340162612 1599981990 775920947 1372207259) := by
  exact scalar_horner_cells 54458124 1634334199 498345182 723571740 2009710150 18499383 1556097966 770776551 815096635 1957985225 1197768217 1983072240 1941027586 1943297118 1032941463 857717480 2051995185 1441945077 1123133046 1863326724 855147555 1340162612 1599981990 775920947 1372207259
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (106628203807552099) 1441945077 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (65228210582990090) 1123133046 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (107994394670449500) 1863326724 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (105704722975518814) 855147555 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (105828315439386015) 1340162612 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (56252055832893378) 1599981990 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (46709685653584071) 775920947 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (111747809047229575) 1372207259 2147483647).mpr (by norm_num))
theorem SecondEncoder10N0_0Join : (word 924686062 132879267 666699841 1246638469 1546266800 828858945 1366956843 282058587) + (word 1083864634 0 0 0 0 0 0 0) * (word 1441945077 1123133046 1863326724 855147555 1340162612 1599981990 775920947 1372207259) = (word 73850973 1512786475 1354976546 978061208 1162880606 93818781 106879124 1161687966) := by
  exact scalar_horner_cells 1083864634 924686062 132879267 666699841 1246638469 1546266800 828858945 1366956843 282058587 1441945077 1123133046 1863326724 855147555 1340162612 1599981990 775920947 1372207259 73850973 1512786475 1354976546 978061208 1162880606 93818781 106879124 1161687966
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1562873274055392880) 73850973 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1217324187968974431) 1512786475 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2019593938397378857) 1354976546 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (926864192962708339) 978061208 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1452554860502130808) 1162880606 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1734163894826800605) 93818781 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (840993274600045241) 106879124 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1487286918830236793) 1161687966 2147483647).mpr (by norm_num))
theorem SecondEncoder10N0_0 : naturalEval (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) (word 54458124 0 0 0 0 0 0 0) = (word 73850973 1512786475 1354976546 978061208 1162880606 93818781 106879124 1161687966) := by
  rw [natural_eval_four (n := 16),SecondEncoder10Double0,SecondEncoder10Twice0]
  have hl0 : laneCoefficients 16 0 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+0) = 0+4*j.val
    omega
  rw [hl0]
  rw [SecondEncoder10N1_0]
  have hl1 : laneCoefficients 16 1 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+1) = 1+4*j.val
    omega
  rw [hl1]
  rw [SecondEncoder10N1_1]
  have hl2 : laneCoefficients 16 2 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+2) = 2+4*j.val
    omega
  rw [hl2]
  rw [SecondEncoder10N1_2]
  have hl3 : laneCoefficients 16 3 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+3) = 3+4*j.val
    omega
  rw [hl3]
  rw [SecondEncoder10N1_3]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1083864634 0 0 0 0 0 0 0)*b) SecondEncoder10N0_0Even SecondEncoder10N0_0Odd) SecondEncoder10N0_0Join
theorem SecondEncoder10Actual : ConcreteProjection.secondEncoder FinalMessageValues
    (parentIndex (pinnedQueries ⟨10,by omega⟩)) = Second10Value := by
  unfold ConcreteProjection.secondEncoder
  change naturalEval FinalMessageValues (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine16X ⟨912,by omega⟩)) = _
  rw [SecondEncoder10X]
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (54458124:ZMod AspisCircleGroupOrder.P) = (word 54458124 0 0 0 0 0 0 0) from embedded_scalar_word 54458124,Second10Value]
  simpa only [Nat.one_mul,Nat.zero_add] using SecondEncoder10N0_0
#print axioms SecondEncoder10X
#print axioms SecondEncoder10Actual
end AspisRefine.PinnedArithmetic
