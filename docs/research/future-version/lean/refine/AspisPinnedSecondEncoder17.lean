import AspisPinnedSecondEncoder16
import AspisPinnedNaturalEvalCells
import AspisPinnedScalarHornerCells
import R1NaturalEmbedding
import AspisPinnedFinalCoordinates
import AspisPinnedSecondValue17
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 AspisCircleTensorBinding AspisCircleGroupOrder
open AspisRefine.Pinned
attribute [local irreducible] naturalEval FinalMessageValues word
theorem CirclePower1984831488 : (g^(1984831488:Nat)).val = (1616136201,1185492993) := by
  exact circle_power_even 992415744 234342612 384462998 1616136201 1185492993 CirclePower992415744 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-92895337032165460) 1616136201 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (180192126337341552) 1185492993 2147483647).mpr (by norm_num))
theorem SecondEncoder17X : AspisV5FriReleasedLineGeometry.storedLine16X ⟨14647,by omega⟩ = (1616136201:ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine16X AspisV5FriReleasedLineGeometry.storedLine16Point AspisV5FriReleasedLineGeometry.line16Point
  change AspisCircleGroupOrder.X (g^(1984831488:Int)) = _
  exact circle_nat_coordinate 1984831488 1616136201 1185492993 CirclePower1984831488
theorem SecondEncoder17Double0 : doubledFactor ((word 1616136201 0 0 0 0 0 0 0)) 1 = (word 1163356090 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1616136201 : ZMod AspisCircleGroupOrder.P) 1 = 1163356090 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5223792440365424801) 1163356090 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1616136201:ZMod AspisCircleGroupOrder.P) = (word 1616136201 0 0 0 0 0 0 0) from embedded_scalar_word 1616136201,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1163356090:ZMod AspisCircleGroupOrder.P) = (word 1163356090 0 0 0 0 0 0 0) from embedded_scalar_word 1163356090] at hm
  exact hm
theorem SecondEncoder17Double1 : doubledFactor ((word 1163356090 0 0 0 0 0 0 0)) 1 = (word 671569231 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1163356090 : ZMod AspisCircleGroupOrder.P) 1 = 671569231 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2706794784280176199) 671569231 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1163356090:ZMod AspisCircleGroupOrder.P) = (word 1163356090 0 0 0 0 0 0 0) from embedded_scalar_word 1163356090,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (671569231:ZMod AspisCircleGroupOrder.P) = (word 671569231 0 0 0 0 0 0 0) from embedded_scalar_word 671569231] at hm
  exact hm
theorem SecondEncoder17Double2 : doubledFactor ((word 671569231 0 0 0 0 0 0 0)) 1 = (word 109594683 0 0 0 0 0 0 0) := by
  have h : doubledFactor (671569231 : ZMod AspisCircleGroupOrder.P) 1 = 109594683 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (902010464051862721) 109594683 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (671569231:ZMod AspisCircleGroupOrder.P) = (word 671569231 0 0 0 0 0 0 0) from embedded_scalar_word 671569231,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (109594683:ZMod AspisCircleGroupOrder.P) = (word 109594683 0 0 0 0 0 0 0) from embedded_scalar_word 109594683] at hm
  exact hm
theorem SecondEncoder17Double3 : doubledFactor ((word 109594683 0 0 0 0 0 0 0)) 1 = (word 785197807 0 0 0 0 0 0 0) := by
  have h : doubledFactor (109594683 : ZMod AspisCircleGroupOrder.P) 1 = 785197807 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (24021989083740977) 785197807 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (109594683:ZMod AspisCircleGroupOrder.P) = (word 109594683 0 0 0 0 0 0 0) from embedded_scalar_word 109594683,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (785197807:ZMod AspisCircleGroupOrder.P) = (word 785197807 0 0 0 0 0 0 0) from embedded_scalar_word 785197807] at hm
  exact hm
theorem SecondEncoder17Double4 : doubledFactor ((word 785197807 0 0 0 0 0 0 0)) 1 = (word 2116818351 0 0 0 0 0 0 0) := by
  have h : doubledFactor (785197807 : ZMod AspisCircleGroupOrder.P) 1 = 2116818351 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1233071192235218497) 2116818351 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (785197807:ZMod AspisCircleGroupOrder.P) = (word 785197807 0 0 0 0 0 0 0) from embedded_scalar_word 785197807,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (2116818351:ZMod AspisCircleGroupOrder.P) = (word 2116818351 0 0 0 0 0 0 0) from embedded_scalar_word 2116818351] at hm
  exact hm
theorem SecondEncoder17Double5 : doubledFactor ((word 2116818351 0 0 0 0 0 0 0)) 1 = (word 1824132865 0 0 0 0 0 0 0) := by
  have h : doubledFactor (2116818351 : ZMod AspisCircleGroupOrder.P) 1 = 1824132865 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (8961839862260718401) 1824132865 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (2116818351:ZMod AspisCircleGroupOrder.P) = (word 2116818351 0 0 0 0 0 0 0) from embedded_scalar_word 2116818351,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1824132865:ZMod AspisCircleGroupOrder.P) = (word 1824132865 0 0 0 0 0 0 0) from embedded_scalar_word 1824132865] at hm
  exact hm
theorem SecondEncoder17Twice0 : doubledFactor (word 1616136201 0 0 0 0 0 0 0) 2 = (word 671569231 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder17Double0,SecondEncoder17Double1]
theorem SecondEncoder17Twice2 : doubledFactor (word 671569231 0 0 0 0 0 0 0) 2 = (word 785197807 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder17Double2,SecondEncoder17Double3]
theorem SecondEncoder17Twice4 : doubledFactor (word 785197807 0 0 0 0 0 0 0) 2 = (word 1824132865 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder17Double4,SecondEncoder17Double5]
theorem SecondEncoder17N2_0Even : (word 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200) + (word 785197807 0 0 0 0 0 0 0) * (word 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909) = (word 1691137658 1495989422 1705979270 2114351893 1957736298 1437142687 1211078464 2066795019) := by
  exact scalar_horner_cells 785197807 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909 1691137658 1495989422 1705979270 2114351893 1957736298 1437142687 1211078464 2066795019
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (590149866759090720) 1691137658 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (634495382399656014) 1495989422 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1244433622289936884) 1705979270 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (28118300437162034) 2114351893 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1069043193515126061) 1957736298 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (834762249049323248) 1437142687 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (169592093394243848) 1211078464 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1445624472115675763) 2066795019 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_0Odd : (word 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927) + (word 785197807 0 0 0 0 0 0 0) * (word 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409) = (word 454528258 1064909843 563248706 1283911215 903473658 1884053013 161537672 751538081) := by
  exact scalar_horner_cells 785197807 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409 454528258 1064909843 563248706 1283911215 903473658 1884053013 161537672 751538081
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1023015006774663053) 454528258 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (733950091305039011) 1064909843 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (548731954121901222) 563248706 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (900321205197325172) 1283911215 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (469009420090959568) 903473658 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1397462544796535942) 1884053013 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1352171125116312981) 161537672 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (865505804642796990) 751538081 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_0Join : (word 1691137658 1495989422 1705979270 2114351893 1957736298 1437142687 1211078464 2066795019) + (word 2116818351 0 0 0 0 0 0 0) * (word 454528258 1064909843 563248706 1283911215 903473658 1884053013 161537672 751538081) = (word 730056790 449695804 765373177 1028673030 484848043 1306718686 1212582452 1727266061) := by
  exact scalar_horner_cells 2116818351 1691137658 1495989422 1705979270 2114351893 1957736298 1437142687 1211078464 2066795019 454528258 1064909843 563248706 1283911215 903473658 1884053013 161537672 751538081 730056790 449695804 765373177 1028673030 484848043 1306718686 1212582452 1727266061
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (962153759273600216) 730056790 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2254220699318918315) 449695804 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1192295198743783076) 765373177 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2717806823081058358) 1028673030 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1912489620857234256) 484848043 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3988197993612384250) 1306718686 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (341945909678497336) 1212582452 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1590869603402919450) 1727266061 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_0 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) (word 785197807 0 0 0 0 0 0 0) = (word 730056790 449695804 765373177 1028673030 484848043 1306718686 1212582452 1727266061) := by
  rw [natural_eval_four (n := 1),SecondEncoder17Double4,SecondEncoder17Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2116818351 0 0 0 0 0 0 0)*b) SecondEncoder17N2_0Even SecondEncoder17N2_0Odd) SecondEncoder17N2_0Join
theorem SecondEncoder17N2_4Even : (word 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626) + (word 785197807 0 0 0 0 0 0 0) * (word 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860) = (word 1550782078 1309822264 465709010 580451047 1668229421 1408434662 2070097617 987782871) := by
  exact scalar_horner_cells 785197807 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860 1550782078 1309822264 465709010 580451047 1668229421 1408434662 2070097617 987782871
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1120657936794013077) 1550782078 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1294573894717656326) 1309822264 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1921115713995093) 465709010 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1191154180367667730) 580451047 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1570827080484373341) 1668229421 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (493440687065327237) 1408434662 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (731826757116837300) 2070097617 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (163390918460139646) 987782871 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_4Odd : (word 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811) + (word 785197807 0 0 0 0 0 0 0) * (word 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635) = (word 2020083328 1552429949 1879419180 481060890 1350297080 1121161122 516850106 572456429) := by
  exact scalar_horner_cells 785197807 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635 2020083328 1552429949 1879419180 481060890 1350297080 1121161122 516850106 572456429
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (988429174319927375) 2020083328 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1523251734095386810) 1552429949 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1452896854431905073) 1879419180 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1049029387477752515) 481060890 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (57571909770072903) 1350297080 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1408422123746893495) 1121161122 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (627556404343042887) 516850106 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (393083870552389256) 572456429 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_4Join : (word 1550782078 1309822264 465709010 580451047 1668229421 1408434662 2070097617 987782871) + (word 2116818351 0 0 0 0 0 0 0) * (word 2020083328 1552429949 1879419180 481060890 1350297080 1121161122 516850106 572456429) = (word 1220796045 1981329881 1350406234 767155526 2012505167 185712916 1904739039 88254271) := by
  exact scalar_horner_cells 2116818351 1550782078 1309822264 465709010 580451047 1668229421 1408434662 2070097617 987782871 2020083328 1552429949 1879419180 481060890 1350297080 1121161122 516850106 572456429 1220796045 1981329881 1350406234 767155526 2012505167 185712916 1904739039 88254271
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4276149460810334206) 1220796045 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3286212205995016363) 1981329881 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3978389009911081190) 1350406234 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1018318520480843437) 767155526 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2858333639913944501) 2012505167 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2373294438885784484) 185712916 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1094077791167192823) 1904739039 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1211786275042911450) 88254271 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_4 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) (word 785197807 0 0 0 0 0 0 0) = (word 1220796045 1981329881 1350406234 767155526 2012505167 185712916 1904739039 88254271) := by
  rw [natural_eval_four (n := 1),SecondEncoder17Double4,SecondEncoder17Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2116818351 0 0 0 0 0 0 0)*b) SecondEncoder17N2_4Even SecondEncoder17N2_4Odd) SecondEncoder17N2_4Join
theorem SecondEncoder17N2_8Even : (word 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522) + (word 785197807 0 0 0 0 0 0 0) * (word 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864) = (word 352975489 313595048 783485146 1736473941 1549451697 1040755348 1177239241 1977186121) := by
  exact scalar_horner_cells 785197807 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864 352975489 313595048 783485146 1736473941 1549451697 1040755348 1177239241 1977186121
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1595538420455767814) 352975489 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (931640896008839101) 313595048 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (289533278751934179) 783485146 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (273237155884238296) 1736473941 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (988054523852240124) 1549451697 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (886574260186590565) 1040755348 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (93806525726897590) 1177239241 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (837550765694930770) 1977186121 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_8Odd : (word 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772) + (word 785197807 0 0 0 0 0 0 0) * (word 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549) = (word 65811599 1556034632 2132509371 1450645765 1774459026 167993009 1910567283 2008607984) := by
  exact scalar_horner_cells 785197807 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549 65811599 1556034632 2132509371 1450645765 1774459026 167993009 1910567283 2008607984
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (589597594616782024) 65811599 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1615004229194999988) 1556034632 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (920757502244364952) 2132509371 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (201187786456404626) 1450645765 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1167223965976787084) 1774459026 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (883215807490801279) 167993009 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (86435458493106245) 1910567283 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (231592955705252815) 2008607984 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_8Join : (word 352975489 313595048 783485146 1736473941 1549451697 1040755348 1177239241 1977186121) + (word 2116818351 0 0 0 0 0 0 0) * (word 65811599 1556034632 2132509371 1450645765 1774459026 167993009 1910567283 2008607984) = (word 306413787 1887167175 1403623773 1611597048 1019542787 1264955044 482566578 1207329904) := by
  exact scalar_horner_cells 2116818351 352975489 313595048 783485146 1736473941 1549451697 1040755348 1177239241 1977186121 65811599 1556034632 2132509371 1450645765 1774459026 167993009 1910567283 2008607984 306413787 1887167175 1403623773 1611597048 1019542787 1264955044 482566578 1207329904
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (139311200824828738) 306413787 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3293842664122726880) 1887167175 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4514134970995752367) 1403623773 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3070753577888907456) 1611597048 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3756207430883837823) 1019542787 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (355610685331663507) 1264955044 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4044323886651849574) 482566578 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4251858242473500505) 1207329904 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_8 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) (word 785197807 0 0 0 0 0 0 0) = (word 306413787 1887167175 1403623773 1611597048 1019542787 1264955044 482566578 1207329904) := by
  rw [natural_eval_four (n := 1),SecondEncoder17Double4,SecondEncoder17Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2116818351 0 0 0 0 0 0 0)*b) SecondEncoder17N2_8Even SecondEncoder17N2_8Odd) SecondEncoder17N2_8Join
theorem SecondEncoder17N2_12Even : (word 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325) + (word 785197807 0 0 0 0 0 0 0) * (word 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738) = (word 1820912517 677816231 148666604 608020308 946499354 1903724279 1686782278 714473830) := by
  exact scalar_horner_cells 785197807 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738 1820912517 677816231 148666604 608020308 946499354 1903724279 1686782278 714473830
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (605299934521721179) 1820912517 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (619601313326702446) 677816231 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (937791924664078169) 148666604 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (104440655871708898) 608020308 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1287191171993461760) 946499354 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (140962844979948812) 1903724279 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1483450933741204415) 1686782278 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1398273768459512891) 714473830 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_12Odd : (word 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223) + (word 785197807 0 0 0 0 0 0 0) * (word 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288) = (word 961772549 785348586 543056466 1146829609 556670199 136509018 1458744541 2071781529) := by
  exact scalar_horner_cells 785197807 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288 961772549 785348586 543056466 1146829609 556670199 136509018 1458744541 2071781529
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (823064194331656953) 961772549 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (445138573720850833) 785348586 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (331358840399065114) 543056466 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (673422553979176620) 1146829609 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (317638256006867032) 556670199 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1276478423240608160) 136509018 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1084133249218474489) 1458744541 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1518797353167170639) 2071781529 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_12Join : (word 1820912517 677816231 148666604 608020308 946499354 1903724279 1686782278 714473830) + (word 2116818351 0 0 0 0 0 0 0) * (word 961772549 785348586 543056466 1146829609 556670199 136509018 1458744541 2071781529) = (word 1965361262 594291687 1232238512 1994575496 1551454447 185698404 239952298 895847405) := by
  exact scalar_horner_cells 2116818351 1820912517 677816231 148666604 608020308 946499354 1903724279 1686782278 714473830 961772549 785348586 543056466 1146829609 556670199 136509018 1458744541 2071781529 1965361262 594291687 1232238512 1994575496 1551454447 185698404 239952298 895847405
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2035897783032159216) 1965361262 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1662440299454517917) 594291687 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1149551893006674170) 1232238512 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2427629962409375067) 1994575496 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1178369693644521203) 1551454447 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (288964796283113597) 185698404 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3087897215496654169) 239952298 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4385585160564512509) 895847405 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_12 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) (word 785197807 0 0 0 0 0 0 0) = (word 1965361262 594291687 1232238512 1994575496 1551454447 185698404 239952298 895847405) := by
  rw [natural_eval_four (n := 1),SecondEncoder17Double4,SecondEncoder17Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2116818351 0 0 0 0 0 0 0)*b) SecondEncoder17N2_12Even SecondEncoder17N2_12Odd) SecondEncoder17N2_12Join
theorem SecondEncoder17N1_0Even : (word 730056790 449695804 765373177 1028673030 484848043 1306718686 1212582452 1727266061) + (word 671569231 0 0 0 0 0 0 0) * (word 1220796045 1981329881 1350406234 767155526 2012505167 185712916 1904739039 88254271) = (word 1568057242 693582550 1357771358 458917994 38510517 142301626 164461062 342599145) := by
  exact scalar_horner_cells 671569231 730056790 449695804 765373177 1028673030 484848043 1306718686 1212582452 1727266061 1220796045 1981329881 1350406234 767155526 2012505167 185712916 1904739039 88254271 1568057242 693582550 1357771358 458917994 38510517 142301626 164461062 342599145
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (819849061878548185) 1568057242 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1330600184990187315) 693582550 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (906891276870359231) 1357771358 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (515198047681893536) 458917994 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1351536547870564620) 38510517 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (124719081491606282) 142301626 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1279164132889491461) 164461062 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (59268854635201662) 342599145 2147483647).mpr (by norm_num))
theorem SecondEncoder17N1_0Odd : (word 306413787 1887167175 1403623773 1611597048 1019542787 1264955044 482566578 1207329904) + (word 671569231 0 0 0 0 0 0 0) * (word 1965361262 594291687 1232238512 1994575496 1551454447 185698404 239952298 895847405) = (word 337766793 534116175 1552020298 1770363166 965248851 1716131445 2016474992 1710231153) := by
  exact scalar_horner_cells 671569231 306413787 1887167175 1403623773 1611597048 1019542787 1264955044 482566578 1207329904 1965361262 594291687 1232238512 1994575496 1551454447 185698404 239952298 895847405 337766793 534116175 1552020298 1770363166 965248851 1716131445 2016474992 1710231153
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1319876151664943309) 337766793 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (399108013115449872) 534116175 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (827533471316048045) 1552020298 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1339495533631760624) 1770363166 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1041909070922863044) 965248851 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (124709335637162368) 1716131445 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (161144580727109416) 2016474992 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (601623554076525459) 1710231153 2147483647).mpr (by norm_num))
theorem SecondEncoder17N1_0Join : (word 1568057242 693582550 1357771358 458917994 38510517 142301626 164461062 342599145) + (word 109594683 0 0 0 0 0 0 0) * (word 337766793 534116175 1552020298 1770363166 965248851 1716131445 2016474992 1710231153) = (word 1388644484 1791844080 794192410 294117120 64606133 591384623 475022409 1846184758) := by
  exact scalar_horner_cells 109594683 1568057242 693582550 1357771358 458917994 38510517 142301626 164461062 342599145 337766793 534116175 1552020298 1770363166 965248851 1716131445 2016474992 1710231153 1388644484 1791844080 794192410 294117120 64606133 591384623 475022409 1846184758
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (37017446174818861) 1388644484 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (58536293577880075) 1791844080 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (170093173926646892) 794192410 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (194022390431564372) 294117120 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (105786141879969750) 64606133 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (188078881843408561) 591384623 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (220994937690128598) 475022409 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (187432241412358644) 1846184758 2147483647).mpr (by norm_num))
theorem SecondEncoder17N1_0 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) (word 671569231 0 0 0 0 0 0 0) = (word 1388644484 1791844080 794192410 294117120 64606133 591384623 475022409 1846184758) := by
  rw [natural_eval_four (n := 4),SecondEncoder17Double2,SecondEncoder17Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+0) = 0+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder17N2_0]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+1) = 4+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder17N2_4]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+2) = 8+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder17N2_8]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+3) = 12+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder17N2_12]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 109594683 0 0 0 0 0 0 0)*b) SecondEncoder17N1_0Even SecondEncoder17N1_0Odd) SecondEncoder17N1_0Join
theorem SecondEncoder17N2_1Even : (word 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410) + (word 785197807 0 0 0 0 0 0 0) * (word 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958) = (word 1635406222 964161597 1166660039 220733856 156787134 83670440 1962156002 1672806728) := by
  exact scalar_horner_cells 785197807 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958 1635406222 964161597 1166660039 220733856 156787134 83670440 1962156002 1672806728
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (973870121719336480) 1635406222 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (528467725451588364) 964161597 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (899721165936847491) 1166660039 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (817791288013578224) 220733856 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (587766967977905115) 156787134 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1002747914736878035) 83670440 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (642276738321119566) 1962156002 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (269656525339425516) 1672806728 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_1Odd : (word 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642) + (word 785197807 0 0 0 0 0 0 0) * (word 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752) = (word 43138932 1567839263 2140345631 2045249918 934104587 2070090068 1755449589 1800317633) := by
  exact scalar_horner_cells 785197807 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752 43138932 1567839263 2140345631 2045249918 934104587 2070090068 1755449589 1800317633
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (460852067306025581) 43138932 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1081763816803200820) 1567839263 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (255300492400070716) 2140345631 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1542617619710284900) 2045249918 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1178822041130059070) 934104587 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1067958800285090711) 2070090068 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (737054082038821733) 1755449589 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1355481283818382506) 1800317633 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_1Join : (word 1635406222 964161597 1166660039 220733856 156787134 83670440 1962156002 1672806728) + (word 2116818351 0 0 0 0 0 0 0) * (word 43138932 1567839263 2140345631 2045249918 934104587 2070090068 1755449589 1800317633) = (word 622923526 614904503 1826981359 157309573 1526556695 1244755480 1303634588 1936717190) := by
  exact scalar_horner_cells 2116818351 1635406222 964161597 1166660039 220733856 156787134 83670440 1962156002 1672806728 43138932 1567839263 2140345631 2045249918 934104587 2070090068 1755449589 1800317633 622923526 614904503 1826981359 157309573 1526556695 1244755480 1303634588 1936717190
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (91317284535547354) 622923526 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3318830924300876910) 614904503 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4530722910350134520) 1826981359 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4329422559024379074) 157309573 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1977329731671663171) 1526556695 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4382004644248908308) 1244755480 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3715967906212763741) 1303634588 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3810945404836089911) 1936717190 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_1 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) (word 785197807 0 0 0 0 0 0 0) = (word 622923526 614904503 1826981359 157309573 1526556695 1244755480 1303634588 1936717190) := by
  rw [natural_eval_four (n := 1),SecondEncoder17Double4,SecondEncoder17Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2116818351 0 0 0 0 0 0 0)*b) SecondEncoder17N2_1Even SecondEncoder17N2_1Odd) SecondEncoder17N2_1Join
theorem SecondEncoder17N2_5Even : (word 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055) + (word 785197807 0 0 0 0 0 0 0) * (word 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331) = (word 722167143 926733358 501652953 848718694 2137109516 1555646856 1627401235 610643114) := by
  exact scalar_horner_cells 785197807 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331 722167143 926733358 501652953 848718694 2137109516 1555646856 1627401235 610643114
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1072427216337852329) 722167143 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (398254474657730435) 926733358 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (576752419470609231) 501652953 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (991585974109652741) 848718694 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (888485416502076030) 2137109516 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (52861271451742065) 1555646856 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1219193576893269985) 1627401235 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1365050158374611172) 610643114 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_5Odd : (word 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285) + (word 785197807 0 0 0 0 0 0 0) * (word 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097) = (word 22720486 1454696009 923207696 372970833 129375783 1523841753 1333387123 1534745039) := by
  exact scalar_horner_cells 785197807 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097 22720486 1454696009 923207696 372970833 129375783 1523841753 1333387123 1534745039
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1241353282948323182) 22720486 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (665180791222731130) 1454696009 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (732976699103177527) 923207696 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1308077633877877238) 372970833 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (150898352392104870) 129375783 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (388622012518147975) 1523841753 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (835192422132316489) 1333387123 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1677281527667133564) 1534745039 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_5Join : (word 722167143 926733358 501652953 848718694 2137109516 1555646856 1627401235 610643114) + (word 2116818351 0 0 0 0 0 0 0) * (word 22720486 1454696009 923207696 372970833 129375783 1523841753 1333387123 1534745039) = (word 2035629614 734932133 1214009462 1536127956 497512781 470385679 79671810 1646722593) := by
  exact scalar_horner_cells 2116818351 722167143 926733358 501652953 848718694 2137109516 1555646856 1627401235 610643114 22720486 1454696009 923207696 372970833 129375783 1523841753 1333387123 1534745039 2035629614 734932133 1214009462 1536127956 497512781 470385679 79671810 1646722593
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (48095142430605729) 2035629614 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3079327207904394517) 734932133 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1954262993178882249) 1214009462 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (789511504530875077) 1536127956 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (273865033766503349) 497512781 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3225696188326056159) 470385679 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2822538332580895408) 79671810 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3248776463272053803) 1646722593 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_5 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) (word 785197807 0 0 0 0 0 0 0) = (word 2035629614 734932133 1214009462 1536127956 497512781 470385679 79671810 1646722593) := by
  rw [natural_eval_four (n := 1),SecondEncoder17Double4,SecondEncoder17Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2116818351 0 0 0 0 0 0 0)*b) SecondEncoder17N2_5Even SecondEncoder17N2_5Odd) SecondEncoder17N2_5Join
theorem SecondEncoder17N2_9Even : (word 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041) + (word 785197807 0 0 0 0 0 0 0) * (word 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747) = (word 599548202 1445121594 465610650 107834982 1194357849 499360993 967730208 494671167) := by
  exact scalar_horner_cells 785197807 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747 599548202 1445121594 465610650 107834982 1194357849 499360993 967730208 494671167
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (721866281962386956) 599548202 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (392300984786704101) 1445121594 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1520459072259564713) 465610650 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (530743112368277069) 107834982 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (848601234723227570) 1194357849 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (450341413062952607) 499360993 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1023674589710171877) 967730208 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1234152515201328870) 494671167 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_9Odd : (word 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742) + (word 785197807 0 0 0 0 0 0 0) * (word 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285) = (word 1204848460 553182500 548695187 1036537968 817309442 1307330882 690136901 568908666) := by
  exact scalar_horner_cells 785197807 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285 1204848460 553182500 548695187 1036537968 817309442 1307330882 690136901 568908666
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1470309565995243975) 1204848460 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1339338291514462971) 553182500 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (260868181465683998) 548695187 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (204704707126086847) 1036537968 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1554622099313714658) 817309442 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1009939802187119478) 1307330882 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1601659584558017909) 690136901 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1403661439712050737) 568908666 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_9Join : (word 599548202 1445121594 465610650 107834982 1194357849 499360993 967730208 494671167) + (word 2116818351 0 0 0 0 0 0 0) * (word 1204848460 553182500 548695187 1036537968 817309442 1307330882 690136901 568908666) = (word 1178344230 96715403 1736428935 1629229431 2062834259 611553673 243248341 1276118395) := by
  exact scalar_horner_cells 2116818351 599548202 1445121594 465610650 107834982 1194357849 499360993 967730208 494671167 1204848460 553182500 548695187 1036537968 817309442 1307330882 690136901 568908666 1178344230 96715403 1736428935 1629229431 2062834259 611553673 243248341 1276118395
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2550445330901637662) 1178344230 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1170986868897179094) 96715403 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1161488041412587287) 1736428935 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2194162592278485750) 1629229431 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1730095626465527991) 2062834259 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2767382002345976575) 611553673 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1460894457706800459) 243248341 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1204276304726400933) 1276118395 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_9 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) (word 785197807 0 0 0 0 0 0 0) = (word 1178344230 96715403 1736428935 1629229431 2062834259 611553673 243248341 1276118395) := by
  rw [natural_eval_four (n := 1),SecondEncoder17Double4,SecondEncoder17Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2116818351 0 0 0 0 0 0 0)*b) SecondEncoder17N2_9Even SecondEncoder17N2_9Odd) SecondEncoder17N2_9Join
theorem SecondEncoder17N2_13Even : (word 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509) + (word 785197807 0 0 0 0 0 0 0) * (word 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963) = (word 399615272 1540323397 1994230993 1608980567 2102427088 1090484270 340602654 1958334371) := by
  exact scalar_horner_cells 785197807 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963 399615272 1540323397 1994230993 1608980567 2102427088 1090484270 340602654 1958334371
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1537561799462001801) 399615272 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1440406758489375652) 1540323397 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1307805761921943551) 1994230993 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1487709254148966649) 1608980567 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1488979343043242027) 2102427088 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (520217711881427373) 1090484270 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (254732223477658599) 340602654 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1275786228805979650) 1958334371 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_13Odd : (word 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964) + (word 785197807 0 0 0 0 0 0 0) * (word 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140) = (word 510186610 871811156 669025039 931505246 1414740876 931693325 608690976 889404797) := by
  exact scalar_horner_cells 785197807 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140 510186610 871811156 669025039 931505246 1414740876 931693325 608690976 889404797
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (298332332876696856) 510186610 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (444002368126973114) 871811156 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (931621384327852450) 669025039 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (874612082526332482) 931505246 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1607669447117770204) 1414740876 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (930848013452210273) 931693325 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (187533416719409620) 608690976 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (886192415967966944) 889404797 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_13Join : (word 399615272 1540323397 1994230993 1608980567 2102427088 1090484270 340602654 1958334371) + (word 2116818351 0 0 0 0 0 0 0) * (word 510186610 871811156 669025039 931505246 1414740876 931693325 608690976 889404797) = (word 947512166 429531271 872029188 94427071 1833412616 218800232 878072941 1102678966) := by
  exact scalar_horner_cells 2116818351 399615272 1540323397 1994230993 1608980567 2102427088 1090484270 340602654 1958334371 510186610 871811156 669025039 931505246 1414740876 931693325 608690976 889404797 947512166 429531271 872029188 94427071 1833412616 218800232 878072941 1102678966
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1079972378882095382) 947512166 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1845465855167647153) 429531271 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1416204481827921682) 872029188 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1971827400394549913) 94427071 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2994749450329042564) 1833412616 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1972225528954691345) 218800232 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1288488228425503230) 878072941 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1882708397715364118) 1102678966 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_13 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) (word 785197807 0 0 0 0 0 0 0) = (word 947512166 429531271 872029188 94427071 1833412616 218800232 878072941 1102678966) := by
  rw [natural_eval_four (n := 1),SecondEncoder17Double4,SecondEncoder17Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2116818351 0 0 0 0 0 0 0)*b) SecondEncoder17N2_13Even SecondEncoder17N2_13Odd) SecondEncoder17N2_13Join
theorem SecondEncoder17N1_1Even : (word 622923526 614904503 1826981359 157309573 1526556695 1244755480 1303634588 1936717190) + (word 671569231 0 0 0 0 0 0 0) * (word 2035629614 734932133 1214009462 1536127956 497512781 470385679 79671810 1646722593) = (word 1833442349 743387918 569673413 1401458689 1151923758 388482611 444639361 1769088428) := by
  exact scalar_horner_cells 671569231 622923526 614904503 1826981359 157309573 1526556695 1244755480 1303634588 1936717190 2035629614 734932133 1214009462 1536127956 497512781 470385679 79671810 1646722593 1833442349 743387918 569673413 1401458689 1151923758 388482611 444639361 1769088428
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1367066215097730360) 1833442349 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (493557808010904226) 743387918 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (815291402649045081) 569673413 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1031616270285831409) 1401458689 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (334114277275398106) 1151923758 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (315896549964198329) 388482611 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (53505137477712698) 444639361 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1105888227388053173) 1769088428 2147483647).mpr (by norm_num))
theorem SecondEncoder17N1_1Odd : (word 1178344230 96715403 1736428935 1629229431 2062834259 611553673 243248341 1276118395) + (word 671569231 0 0 0 0 0 0 0) * (word 947512166 429531271 872029188 94427071 1833412616 218800232 878072941 1102678966) = (word 1707964670 483606748 1901652438 1163699808 2034271246 1491708679 1183114612 104681538) := by
  exact scalar_horner_cells 671569231 1178344230 96715403 1736428935 1629229431 2062834259 611553673 243248341 1276118395 947512166 429531271 872029188 94427071 1833412616 218800232 878072941 1102678966 1707964670 483606748 1901652438 1163699808 2034271246 1491708679 1183114612 104681538
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (636320017862108576) 1707964670 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (288459985452638004) 483606748 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (585627972931143363) 1901652438 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (63414317086281832) 1163699808 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1231263502695652555) 2034271246 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (146939504158415265) 1491708679 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (589686769992526712) 1183114612 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (740525266512613541) 104681538 2147483647).mpr (by norm_num))
theorem SecondEncoder17N1_1Join : (word 1833442349 743387918 569673413 1401458689 1151923758 388482611 444639361 1769088428) + (word 109594683 0 0 0 0 0 0 0) * (word 1707964670 483606748 1901652438 1163699808 2034271246 1491708679 1183114612 104681538) = (word 1842115622 1502977413 112161916 87562627 1565226129 1465763654 1558411773 1200077136) := by
  exact scalar_horner_cells 109594683 1833442349 743387918 569673413 1401458689 1151923758 388482611 444639361 1769088428 1707964670 483606748 1901652438 1163699808 2034271246 1491708679 1183114612 104681538 1842115622 1502977413 112161916 87562627 1565226129 1465763654 1558411773 1200077136
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (187183848417291959) 1842115622 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (53000728987108802) 1502977413 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (208410996688460567) 112161916 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (127535312966379553) 87562627 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (222945313493308776) 1565226129 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (163483340191836368) 1465763654 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (129663071299447357) 1558411773 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (11472541742150882) 1200077136 2147483647).mpr (by norm_num))
theorem SecondEncoder17N1_1 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) (word 671569231 0 0 0 0 0 0 0) = (word 1842115622 1502977413 112161916 87562627 1565226129 1465763654 1558411773 1200077136) := by
  rw [natural_eval_four (n := 4),SecondEncoder17Double2,SecondEncoder17Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+0) = 1+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder17N2_1]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+1) = 5+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder17N2_5]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+2) = 9+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder17N2_9]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+3) = 13+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder17N2_13]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 109594683 0 0 0 0 0 0 0)*b) SecondEncoder17N1_1Even SecondEncoder17N1_1Odd) SecondEncoder17N1_1Join
theorem SecondEncoder17N2_2Even : (word 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473) + (word 785197807 0 0 0 0 0 0 0) * (word 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432) = (word 785446831 403180531 1335446614 1018382680 45630194 289761127 1694905702 699890306) := by
  exact scalar_horner_cells 785197807 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432 785446831 403180531 1335446614 1018382680 45630194 289761127 1694905702 699890306
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (951402564986394752) 785446831 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1575969121437883601) 403180531 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1563148576278082980) 1335446614 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1393073763813746414) 1018382680 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (138140209943590750) 45630194 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1010911582616973810) 289761127 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (503807260930765141) 1694905702 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (833630717703630097) 699890306 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_2Odd : (word 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874) + (word 785197807 0 0 0 0 0 0 0) * (word 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147) = (word 437393851 1788655887 2123651498 1497232865 279930088 1385617817 289549029 1807208811) := by
  exact scalar_horner_cells 785197807 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147 437393851 1788655887 2123651498 1497232865 279930088 1385617817 289549029 1807208811
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1358102962703971029) 437393851 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1551538850638880853) 1788655887 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (366730266320212787) 2123651498 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1460847083324048516) 1497232865 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (559616442491147399) 279930088 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (712586056721997597) 1385617817 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (504114910180161335) 289549029 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1012049421902333503) 1807208811 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_2Join : (word 785446831 403180531 1335446614 1018382680 45630194 289761127 1694905702 699890306) + (word 2116818351 0 0 0 0 0 0 0) * (word 437393851 1788655887 2123651498 1497232865 279930088 1385617817 289549029 1807208811) = (word 220443004 1845741134 341518913 735939996 1714924540 1811063817 1160078550 1931441468) := by
  exact scalar_horner_cells 2116818351 785446831 403180531 1335446614 1018382680 45630194 289761127 1694905702 699890306 437393851 1788655887 2123651498 1497232865 279930088 1385617817 289549029 1807208811 220443004 1845741134 341518913 735939996 1714924540 1811063817 1160078550 1931441468
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (925883331196806532) 220443004 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3786259605628962868) 1845741134 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4495384463430486412) 341518913 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3169370005370688295) 735939996 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (592561147321075082) 1714924540 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2933101222787920894) 1811063817 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (612922699796336881) 1160078550 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3825532775913580967) 1931441468 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_2 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) (word 785197807 0 0 0 0 0 0 0) = (word 220443004 1845741134 341518913 735939996 1714924540 1811063817 1160078550 1931441468) := by
  rw [natural_eval_four (n := 1),SecondEncoder17Double4,SecondEncoder17Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2116818351 0 0 0 0 0 0 0)*b) SecondEncoder17N2_2Even SecondEncoder17N2_2Odd) SecondEncoder17N2_2Join
theorem SecondEncoder17N2_6Even : (word 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071) + (word 785197807 0 0 0 0 0 0 0) * (word 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243) = (word 667477037 1146739847 921564324 2036901935 1624561771 992249162 622540744 2002057340) := by
  exact scalar_horner_cells 785197807 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243 667477037 1146739847 921564324 2036901935 1624561771 992249162 622540744 2002057340
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1099586867168533329) 667477037 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (331891324605407674) 1146739847 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1372664442060576401) 921564324 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (81075534857540774) 2036901935 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (84065484516853298) 1624561771 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (926228767598134522) 992249162 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (866278456245088371) 622540744 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (631645500307463172) 2002057340 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_6Odd : (word 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363) + (word 785197807 0 0 0 0 0 0 0) * (word 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641) = (word 471125011 1681869140 309342260 1928787145 1154973725 10925805 158207317 656604804) := by
  exact scalar_horner_cells 785197807 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641 471125011 1681869140 309342260 1928787145 1154973725 10925805 158207317 656604804
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1591293856868596073) 471125011 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1059801063572697709) 1681869140 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (507494836859451513) 309342260 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (150353599867298095) 1928787145 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1057911251666638530) 1154973725 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1568720068804364734) 10925805 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1668567958921554405) 158207317 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1209762618018831650) 656604804 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_6Join : (word 667477037 1146739847 921564324 2036901935 1624561771 992249162 622540744 2002057340) + (word 2116818351 0 0 0 0 0 0 0) * (word 471125011 1681869140 309342260 1928787145 1154973725 10925805 158207317 656604804) = (word 397416693 1373746143 2024797523 1143811051 746562841 1904039881 1213588080 1952822763) := by
  exact scalar_horner_cells 2116818351 667477037 1146739847 921564324 2036901935 1624561771 992249162 622540744 2002057340 471125011 1681869140 309342260 1928787145 1154973725 10925805 158207317 656604804 397416693 1373746143 2024797523 1143811051 746562841 1904039881 1213588080 1952822763
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (997286069567353898) 397416693 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3560211460679327987) 1373746143 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (654821373629377584) 2024797523 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4082892025745799830) 1143811051 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2444869577627389246) 746562841 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (23127945515696717) 1904039881 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (334896152510615011) 1213588080 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1389913100464015544) 1952822763 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_6 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) (word 785197807 0 0 0 0 0 0 0) = (word 397416693 1373746143 2024797523 1143811051 746562841 1904039881 1213588080 1952822763) := by
  rw [natural_eval_four (n := 1),SecondEncoder17Double4,SecondEncoder17Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2116818351 0 0 0 0 0 0 0)*b) SecondEncoder17N2_6Even SecondEncoder17N2_6Odd) SecondEncoder17N2_6Join
theorem SecondEncoder17N2_10Even : (word 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547) + (word 785197807 0 0 0 0 0 0 0) * (word 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058) = (word 524069793 1916192486 494413948 697521013 1473550263 1417857746 869534575 692626773) := by
  exact scalar_horner_cells 785197807 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058 524069793 1916192486 494413948 697521013 1473550263 1417857746 869534575 692626773
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (846090426237638172) 524069793 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1464734754993550823) 1916192486 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1270207350442478278) 494413948 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (148693409093307321) 697521013 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1081780320120739015) 1473550263 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1051151179567196663) 1417857746 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (178553054832843090) 869534575 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1133738522970223353) 692626773 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_10Odd : (word 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010) + (word 785197807 0 0 0 0 0 0 0) * (word 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762) = (word 503107950 1022114732 896936583 1390260837 1605567311 1808843455 691616243 928257333) := by
  exact scalar_horner_cells 785197807 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762 503107950 1022114732 896936583 1390260837 1605567311 1808843455 691616243 928257333
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (724171343567996270) 503107950 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1040380663918486085) 1022114732 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (981383253581169866) 896936583 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (710068385553603463) 1390260837 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1659802602136758263) 1605567311 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1020804708437819853) 1808843455 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (78533200637015780) 691616243 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1593161452986563944) 928257333 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_10Join : (word 524069793 1916192486 494413948 697521013 1473550263 1417857746 869534575 692626773) + (word 2116818351 0 0 0 0 0 0 0) * (word 503107950 1022114732 896936583 1390260837 1605567311 1808843455 691616243 928257333) = (word 481627640 506868671 1352862031 801985883 1147306682 223098911 1276780351 1395019959) := by
  exact scalar_horner_cells 2116818351 524069793 1916192486 494413948 697521013 1473550263 1417857746 869534575 692626773 503107950 1022114732 896936583 1390260837 1605567311 1808843455 691616243 928257333 481627640 506868671 1352862031 801985883 1147306682 223098911 1276780351 1395019959
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1064988141618060243) 481627640 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2163631223441239418) 506868671 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1898651819072048581) 1352862031 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2942929653135740800) 801985883 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3398694349164074424) 1147306682 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3828993021048100451) 223098911 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1464025955901609868) 1276780351 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1964952157637344656) 1395019959 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_10 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) (word 785197807 0 0 0 0 0 0 0) = (word 481627640 506868671 1352862031 801985883 1147306682 223098911 1276780351 1395019959) := by
  rw [natural_eval_four (n := 1),SecondEncoder17Double4,SecondEncoder17Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2116818351 0 0 0 0 0 0 0)*b) SecondEncoder17N2_10Even SecondEncoder17N2_10Odd) SecondEncoder17N2_10Join
theorem SecondEncoder17N2_14Even : (word 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597) + (word 785197807 0 0 0 0 0 0 0) * (word 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208) = (word 1513049273 22636058 1032760792 1015593856 633715246 2023205076 512538064 1822857518) := by
  exact scalar_horner_cells 785197807 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208 1513049273 22636058 1032760792 1015593856 633715246 2023205076 512538064 1822857518
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (788735852741852817) 1513049273 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (802941038964517084) 22636058 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1229330276785570585) 1032760792 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1124905278807985336) 1015593856 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1144194474759666830) 633715246 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (124473535797344458) 2023205076 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1266714625075063125) 512538064 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (766954684481867453) 1822857518 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_14Odd : (word 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824) + (word 785197807 0 0 0 0 0 0 0) * (word 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825) = (word 82597512 1347197382 909000817 2062522210 1920244719 1076941835 956224570 199329562) := by
  exact scalar_horner_cells 785197807 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825 82597512 1347197382 909000817 2062522210 1920244719 1076941835 956224570 199329562
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (671301491906737211) 82597512 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (738922179802578473) 1347197382 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (803289698853357822) 909000817 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1101151969677897631) 2062522210 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (832451421836783519) 1920244719 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (754273567314633835) 1076941835 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1209664450398496105) 956224570 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1453460678878302599) 199329562 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_14Join : (word 1513049273 22636058 1032760792 1015593856 633715246 2023205076 512538064 1822857518) + (word 2116818351 0 0 0 0 0 0 0) * (word 82597512 1347197382 909000817 2062522210 1920244719 1076941835 956224570 199329562) = (word 1863447282 1602408898 2034905242 667054515 1412244104 1988603837 978257312 471150204) := by
  exact scalar_horner_cells 2116818351 1513049273 22636058 1032760792 1015593856 633715246 2023205076 512538064 1822857518 82597512 1347197382 909000817 2062522210 1920244719 1076941835 956224570 199329562 1863447282 1602408898 2034905242 667054515 1412244104 1988603837 978257312 471150204
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (174843930661591985) 1863447282 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2851772140659393140) 1602408898 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1924189611532353559) 2034905242 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4365984864488669566) 667054515 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4064809260223753615) 1412244104 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2279690241310819161) 1988603837 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2024153717965622134) 978257312 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (421944476561249780) 471150204 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_14 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) (word 785197807 0 0 0 0 0 0 0) = (word 1863447282 1602408898 2034905242 667054515 1412244104 1988603837 978257312 471150204) := by
  rw [natural_eval_four (n := 1),SecondEncoder17Double4,SecondEncoder17Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2116818351 0 0 0 0 0 0 0)*b) SecondEncoder17N2_14Even SecondEncoder17N2_14Odd) SecondEncoder17N2_14Join
theorem SecondEncoder17N1_2Even : (word 220443004 1845741134 341518913 735939996 1714924540 1811063817 1160078550 1931441468) + (word 671569231 0 0 0 0 0 0 0) * (word 397416693 1373746143 2024797523 1143811051 746562841 1904039881 1213588080 1952822763) = (word 1390420302 1543232 304043159 908208067 2097568750 29565950 1669624081 2042434494) := by
  exact scalar_horner_cells 671569231 220443004 1845741134 341518913 735939996 1714924540 1811063817 1160078550 1931441468 397416693 1373746143 2024797523 1143811051 746562841 1904039881 1213588080 1952822763 1390420302 1543232 304043159 908208067 2097568750 29565950 1669624081 2042434494
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (266892823125016087) 1390420302 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (922565642689467167) 1543232 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1359791715793333726) 304043159 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (768148308665311777) 908208067 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (501368634738469811) 2097568750 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1278694600487565328) 29565950 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (815008414796445030) 1669624081 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1311455683158646721) 2042434494 2147483647).mpr (by norm_num))
theorem SecondEncoder17N1_2Odd : (word 481627640 506868671 1352862031 801985883 1147306682 223098911 1276780351 1395019959) + (word 671569231 0 0 0 0 0 0 0) * (word 1863447282 1602408898 2034905242 667054515 1412244104 1988603837 978257312 471150204) = (word 1883462035 828814073 1791970538 618849602 114442255 700540360 1089930384 877334370) := by
  exact scalar_horner_cells 671569231 481627640 506868671 1352862031 801985883 1147306682 223098911 1276780351 1395019959 1863447282 1602408898 2034905242 667054515 1412244104 1988603837 978257312 471150204 1883462035 828814073 1791970538 618849602 114442255 700540360 1089930384 877334370
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1251433858663407782) 1883462035 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1076128511884286109) 828814073 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1366579749880670933) 1791970538 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (447973288475613848) 618849602 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (948419688054870706) 114442255 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1335485149800838258) 700540360 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (656967512016747423) 1089930384 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (316409981580793083) 877334370 2147483647).mpr (by norm_num))
theorem SecondEncoder17N1_2Join : (word 1390420302 1543232 304043159 908208067 2097568750 29565950 1669624081 2042434494) + (word 109594683 0 0 0 0 0 0 0) * (word 1883462035 828814073 1791970538 618849602 114442255 700540360 1089930384 877334370) = (word 829017419 837172485 1531661991 1608087196 332428706 1247239911 629915030 504914256) := by
  exact scalar_horner_cells 109594683 1390420302 1543232 304043159 908208067 2097568750 29565950 1669624081 2042434494 1883462035 828814073 1791970538 618849602 114442255 700540360 1089930384 877334370 829017419 837172485 1531661991 1608087196 332428706 1247239911 629915030 504914256
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (206417426058780207) 829017419 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (90833615597917091) 837172485 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (196390443361492613) 1531661991 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (67822626864074233) 1608087196 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (12542264756098915) 332428706 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (76775498712471830) 1247239911 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (119450576596172353) 629915030 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (96151184207589204) 504914256 2147483647).mpr (by norm_num))
theorem SecondEncoder17N1_2 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) (word 671569231 0 0 0 0 0 0 0) = (word 829017419 837172485 1531661991 1608087196 332428706 1247239911 629915030 504914256) := by
  rw [natural_eval_four (n := 4),SecondEncoder17Double2,SecondEncoder17Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+0) = 2+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder17N2_2]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+1) = 6+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder17N2_6]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+2) = 10+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder17N2_10]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+3) = 14+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder17N2_14]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 109594683 0 0 0 0 0 0 0)*b) SecondEncoder17N1_2Even SecondEncoder17N1_2Odd) SecondEncoder17N1_2Join
theorem SecondEncoder17N2_3Even : (word 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197) + (word 785197807 0 0 0 0 0 0 0) * (word 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545) = (word 842172416 2008833150 1432198208 346492411 872053783 1321032248 172501882 724777046) := by
  exact scalar_horner_cells 785197807 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545 842172416 2008833150 1432198208 346492411 872053783 1321032248 172501882 724777046
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (593631641276548694) 842172416 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1483092261344533347) 2008833150 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1548861803610523915) 1432198208 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1625812420839011946) 346492411 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (523002879841555301) 872053783 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1125613858522620554) 1321032248 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (842405243016086852) 172501882 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (759881888010334012) 724777046 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_3Odd : (word 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592) + (word 785197807 0 0 0 0 0 0 0) * (word 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735) = (word 764503416 1027980338 1150006519 744573408 122991439 776154722 1872749183 549256482) := by
  exact scalar_horner_cells 785197807 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735 764503416 1027980338 1150006519 744573408 122991439 776154722 1872749183 549256482
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (968487487446966526) 764503416 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (604853847688215925) 1027980338 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (232717963547256181) 1150006519 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (102634570721527470) 744573408 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1276812271034853201) 122991439 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (140803380306687623) 776154722 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (790479590495563904) 1872749183 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1427532593034543737) 549256482 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_3Join : (word 842172416 2008833150 1432198208 346492411 872053783 1321032248 172501882 724777046) + (word 2116818351 0 0 0 0 0 0 0) * (word 764503416 1027980338 1150006519 744573408 122991439 776154722 1872749183 549256482) = (word 1937018525 1138089032 381400544 74906570 1684304117 1407855053 1409564703 1799707716) := by
  exact scalar_horner_cells 2116818351 842172416 2008833150 1432198208 346492411 872053783 1321032248 172501882 724777046 764503416 1027980338 1150006519 744573408 122991439 776154722 1872749183 549256482 1937018525 1138089032 381400544 74906570 1684304117 1407855053 1409564703 1799707716
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1618314861233159432) 1937018525 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2176047645954415788) 1138089032 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2434354904621028377) 381400544 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1576126654067502619) 74906570 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (260350535963150872) 1684304117 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1642978560065935670) 1407855053 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3964269837567159115) 1409564703 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1162676201228078228) 1799707716 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_3 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) (word 785197807 0 0 0 0 0 0 0) = (word 1937018525 1138089032 381400544 74906570 1684304117 1407855053 1409564703 1799707716) := by
  rw [natural_eval_four (n := 1),SecondEncoder17Double4,SecondEncoder17Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2116818351 0 0 0 0 0 0 0)*b) SecondEncoder17N2_3Even SecondEncoder17N2_3Odd) SecondEncoder17N2_3Join
theorem SecondEncoder17N2_7Even : (word 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856) + (word 785197807 0 0 0 0 0 0 0) * (word 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086) = (word 1488799358 383505660 1986862262 1293644650 758604355 101238568 297919701 1530459480) := by
  exact scalar_horner_cells 785197807 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086 1488799358 383505660 1986862262 1293644650 758604355 101238568 297919701 1530459480
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1062446058858095711) 1488799358 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (574649826703618826) 383505660 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (52734467268569415) 1986862262 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1271911218454329955) 1293644650 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (185518072186090203) 758604355 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (992128217278007409) 101238568 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (653994872018762519) 297919701 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (604080223649314258) 1530459480 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_7Odd : (word 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752) + (word 785197807 0 0 0 0 0 0 0) * (word 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067) = (word 2118919143 193048817 1363873427 349168794 1066871165 2111513209 1123582997 369934330) := by
  exact scalar_horner_cells 785197807 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067 2118919143 193048817 1363873427 349168794 1066871165 2111513209 1123582997 369934330
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (709099795995537124) 2118919143 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1126115097257716099) 193048817 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1583248316720309930) 1363873427 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (447978349824889019) 349168794 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (737510840384541974) 1066871165 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (580430250966445568) 2111513209 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (725381829180677689) 1123582997 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (715648180555858821) 369934330 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_7Join : (word 1488799358 383505660 1986862262 1293644650 758604355 101238568 297919701 1530459480) + (word 2116818351 0 0 0 0 0 0 0) * (word 2118919143 193048817 1363873427 349168794 1066871165 2111513209 1123582997 369934330) = (word 1206794065 717959024 1549009951 1073031861 1914614601 2139378548 135895803 442751063) := by
  exact scalar_horner_cells 2116818351 1488799358 383505660 1986862262 1293644650 758604355 101238568 297919701 1530459480 2118919143 193048817 1363873427 349168794 1066871165 2111513209 1123582997 369934330 1206794065 717959024 1549009951 1073031861 1914614601 2139378548 135895803 442751063
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4485366927676392551) 1206794065 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (408649278847946427) 717959024 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2887072300701721139) 1549009951 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (739126912029383344) 1073031861 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2258372460983353270) 1914614601 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4469689909291336927) 2139378548 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2378421107219097648) 135895803 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (783083779939349310) 442751063 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_7 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) (word 785197807 0 0 0 0 0 0 0) = (word 1206794065 717959024 1549009951 1073031861 1914614601 2139378548 135895803 442751063) := by
  rw [natural_eval_four (n := 1),SecondEncoder17Double4,SecondEncoder17Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2116818351 0 0 0 0 0 0 0)*b) SecondEncoder17N2_7Even SecondEncoder17N2_7Odd) SecondEncoder17N2_7Join
theorem SecondEncoder17N2_11Even : (word 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563) + (word 785197807 0 0 0 0 0 0 0) * (word 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138) = (word 102125871 1431413505 1086325036 1467730397 927418252 801011016 885022903 302667157) := by
  exact scalar_horner_cells 785197807 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138 102125871 1431413505 1086325036 1467730397 927418252 801011016 885022903 302667157
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1052135612672536999) 102125871 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (843171973246388767) 1431413505 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (408935994052990703) 1086325036 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1500466369875301744) 1467730397 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (470215655236973121) 927418252 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (976864082456046558) 801011016 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1586131334512393376) 885022903 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1599492798940528929) 302667157 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_11Odd : (word 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091) + (word 785197807 0 0 0 0 0 0 0) * (word 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183) = (word 259274296 405263837 870104834 1162559356 79528731 105809337 1326701248 1534596834) := by
  exact scalar_horner_cells 785197807 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183 259274296 405263837 870104834 1162559356 79528731 105809337 1326701248 1534596834
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1093436112818069892) 259274296 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (363497678942832496) 405263837 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (284978395156306516) 870104834 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1324499682634243225) 1162559356 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (62659606496692722) 79528731 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1422937649748898103) 105809337 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (343812000067415134) 1326701248 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (103184559253416772) 1534596834 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_11Join : (word 102125871 1431413505 1086325036 1467730397 927418252 801011016 885022903 302667157) + (word 2116818351 0 0 0 0 0 0 0) * (word 259274296 405263837 870104834 1162559356 79528731 105809337 1326701248 1534596834) = (word 265662823 1021541987 1405675067 398412731 1474645250 6783857 1261924741 2013543264) := by
  exact scalar_horner_cells 2116818351 102125871 1431413505 1086325036 1467730397 927418252 801011016 885022903 302667157 259274296 405263837 870104834 1162559356 79528731 105809337 1326701248 1534596834 265662823 1021541987 1405675067 398412731 1474645250 6783857 1261924741 2013543264
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (548836587817531767) 265662823 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (857869928589686292) 1021541987 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1841853880991333770) 1405675067 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2460926980375272353) 398412731 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (168347878139960833) 1474645250 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (223979147069754303) 6783857 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2808385548946024951) 1261924741 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3248462739900367891) 2013543264 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_11 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) (word 785197807 0 0 0 0 0 0 0) = (word 265662823 1021541987 1405675067 398412731 1474645250 6783857 1261924741 2013543264) := by
  rw [natural_eval_four (n := 1),SecondEncoder17Double4,SecondEncoder17Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2116818351 0 0 0 0 0 0 0)*b) SecondEncoder17N2_11Even SecondEncoder17N2_11Odd) SecondEncoder17N2_11Join
theorem SecondEncoder17N2_15Even : (word 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518) + (word 785197807 0 0 0 0 0 0 0) * (word 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376) = (word 1343764750 1042873640 789097636 1914815131 630496674 1687874600 1734300727 1151716661) := by
  exact scalar_horner_cells 785197807 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376 1343764750 1042873640 789097636 1914815131 630496674 1687874600 1734300727 1151716661
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1392542337098423629) 1343764750 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1453521436329187601) 1042873640 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1275875943061063634) 789097636 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (714277310144873408) 1914815131 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1634624738380081294) 630496674 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (824356125514761498) 1687874600 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1149944621023132451) 1734300727 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (74079783869705950) 1151716661 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_15Odd : (word 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715) + (word 785197807 0 0 0 0 0 0 0) * (word 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641) = (word 912432389 1904991072 747611213 1841153300 154105873 1645116692 1283555849 872316121) := by
  exact scalar_horner_cells 785197807 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641 912432389 1904991072 747611213 1841153300 154105873 1645116692 1283555849 872316121
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (25305555219172988) 912432389 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1611525724795127593) 1904991072 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1235222793386646305) 747611213 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1504053544112542623) 1841153300 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (249625651060000167) 154105873 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (172251110227481123) 1645116692 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (922820247485184457) 1283555849 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (901174382858814002) 872316121 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_15Join : (word 1343764750 1042873640 789097636 1914815131 630496674 1687874600 1734300727 1151716661) + (word 2116818351 0 0 0 0 0 0 0) * (word 912432389 1904991072 747611213 1841153300 154105873 1645116692 1283555849 872316121) = (word 1020970535 976198411 1021119728 732084507 1541077585 1423776140 1720175322 644308412) := by
  exact scalar_horner_cells 2116818351 1343764750 1042873640 789097636 1914815131 630496674 1687874600 1734300727 1151716661 912432389 1904991072 747611213 1841153300 154105873 1645116692 1283555849 872316121 1020970535 976198411 1021119728 732084507 1541077585 1423776140 1720175322 644308412
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1931453626425735289) 1020970535 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4032520060743635912) 976198411 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1582557135880867399) 1021119728 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3897387094359023431) 732084507 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (326214140593772097) 1541077585 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3482413204849889492) 1423776140 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2717054577430885726) 1720175322 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1846534773957653132) 644308412 2147483647).mpr (by norm_num))
theorem SecondEncoder17N2_15 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) (word 785197807 0 0 0 0 0 0 0) = (word 1020970535 976198411 1021119728 732084507 1541077585 1423776140 1720175322 644308412) := by
  rw [natural_eval_four (n := 1),SecondEncoder17Double4,SecondEncoder17Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 2116818351 0 0 0 0 0 0 0)*b) SecondEncoder17N2_15Even SecondEncoder17N2_15Odd) SecondEncoder17N2_15Join
theorem SecondEncoder17N1_3Even : (word 1937018525 1138089032 381400544 74906570 1684304117 1407855053 1409564703 1799707716) + (word 671569231 0 0 0 0 0 0 0) * (word 1206794065 717959024 1549009951 1073031861 1914614601 2139378548 135895803 442751063) = (word 726494 1220256333 197120476 792758790 1075061568 763500263 1271259599 1099675845) := by
  exact scalar_horner_cells 671569231 1937018525 1138089032 381400544 74906570 1684304117 1407855053 1409564703 1799707716 1206794065 717959024 1549009951 1073031861 1914614601 2139378548 135895803 442751063 726494 1220256333 197120476 792758790 1075061568 763500263 1271259599 1099675845
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (810445764144432540) 726494 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (482159190775279576) 1220256333 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1040267421985818225) 197120476 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (720615181805175461) 792758790 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1285796256939245948) 1075061568 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1436740807706111641) 763500263 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (91263441326402196) 1271259599 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (297337992703050269) 1099675845 2147483647).mpr (by norm_num))
theorem SecondEncoder17N1_3Odd : (word 265662823 1021541987 1405675067 398412731 1474645250 6783857 1261924741 2013543264) + (word 671569231 0 0 0 0 0 0 0) * (word 1020970535 976198411 1021119728 732084507 1541077585 1423776140 1720175322 644308412) = (word 289187042 126759838 1860445437 1808710627 42345069 1199298119 1098890226 540021999) := by
  exact scalar_horner_cells 671569231 265662823 1021541987 1405675067 398412731 1474645250 6783857 1261924741 2013543264 1020970535 976198411 1021119728 732084507 1541077585 1423776140 1720175322 644308412 289187042 126759838 1860445437 1808710627 42345069 1199298119 1098890226 540021999
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (685652397329271408) 289187042 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (655584817200233928) 126759838 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (685752591897564235) 1860445437 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (491645429791416848) 1808710627 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1034940290144432385) 42345069 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (956164247462732197) 1199298119 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1155216819442642123) 1098890226 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (432697706787214436) 540021999 2147483647).mpr (by norm_num))
theorem SecondEncoder17N1_3Join : (word 726494 1220256333 197120476 792758790 1075061568 763500263 1271259599 1099675845) + (word 109594683 0 0 0 0 0 0 0) * (word 289187042 126759838 1860445437 1808710627 42345069 1199298119 1098890226 540021999) = (word 1817565143 626568573 1590444769 1423321251 1723184109 2125355833 1492778002 1830832661) := by
  exact scalar_horner_cells 109594683 726494 1220256333 197120476 792758790 1075061568 763500263 1271259599 1099675845 289187042 126759838 1860445437 1808710627 42345069 1199298119 1098890226 540021999 1817565143 626568573 1590444769 1423321251 1723184109 2125355833 1492778002 1830832661
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (31693362196424180) 1817565143 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (13892205482997687) 626568573 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (203894928103931947) 1590444769 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (198225068597555031) 1423321251 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4640795488729695) 1723184109 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (131436697937801540) 2125355833 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (120432527241527957) 1492778002 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (59183540893107162) 1830832661 2147483647).mpr (by norm_num))
theorem SecondEncoder17N1_3 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) (word 671569231 0 0 0 0 0 0 0) = (word 1817565143 626568573 1590444769 1423321251 1723184109 2125355833 1492778002 1830832661) := by
  rw [natural_eval_four (n := 4),SecondEncoder17Double2,SecondEncoder17Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+0) = 3+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder17N2_3]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+1) = 7+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder17N2_7]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+2) = 11+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder17N2_11]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+3) = 15+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder17N2_15]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 109594683 0 0 0 0 0 0 0)*b) SecondEncoder17N1_3Even SecondEncoder17N1_3Odd) SecondEncoder17N1_3Join
theorem SecondEncoder17N0_0Even : (word 1388644484 1791844080 794192410 294117120 64606133 591384623 475022409 1846184758) + (word 1616136201 0 0 0 0 0 0 0) * (word 1842115622 1502977413 112161916 87562627 1565226129 1465763654 1558411773 1200077136) = (word 1589211374 2020377435 33317051 177676158 1779676736 2052021711 126516027 570651478) := by
  exact scalar_horner_cells 1616136201 1388644484 1791844080 794192410 294117120 64606133 591384623 475022409 1846184758 1842115622 1502977413 112161916 87562627 1565226129 1465763654 1558411773 1200077136 1589211374 2020377435 33317051 177676158 1779676736 2052021711 126516027 570651478
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2977109744530476506) 1589211374 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2429016208226472093) 2020377435 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (181268933615313526) 33317051 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (141513131643477147) 177676158 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2529618609892602062) 1779676736 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2368873703930823077) 2052021711 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2518605682884916782) 126516027 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1939488105328185094) 570651478 2147483647).mpr (by norm_num))
theorem SecondEncoder17N0_0Odd : (word 829017419 837172485 1531661991 1608087196 332428706 1247239911 629915030 504914256) + (word 1616136201 0 0 0 0 0 0 0) * (word 1817565143 626568573 1590444769 1423321251 1723184109 2125355833 1492778002 1830832661) = (word 1765184265 1542363070 1014271519 1277376283 31348981 1982515722 1310244198 169145912) := by
  exact scalar_horner_cells 1616136201 829017419 837172485 1531661991 1608087196 332428706 1247239911 629915030 504914256 1817565143 626568573 1590444769 1423321251 1723184109 2125355833 1492778002 1830832661 1765184265 1542363070 1014271519 1277376283 31348981 1982515722 1310244198 169145912
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2937432826107059162) 1765184265 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1012620154071383658) 1542363070 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2570375368403644560) 1014271519 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2300281001001794647) 1277376283 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2784900219875258615) 31348981 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3434864502965050344) 1982515722 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2412532569718565432) 1310244198 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2958874941920175117) 169145912 2147483647).mpr (by norm_num))
theorem SecondEncoder17N0_0Join : (word 1589211374 2020377435 33317051 177676158 1779676736 2052021711 126516027 570651478) + (word 1163356090 0 0 0 0 0 0 0) * (word 1765184265 1542363070 1014271519 1277376283 31348981 1982515722 1310244198 169145912) = (word 1670850582 1010014687 472070420 834994035 11603419 672788693 1068551050 785190699) := by
  exact scalar_horner_cells 1163356090 1589211374 2020377435 33317051 177676158 1779676736 2052021711 126516027 570651478 1765184265 1542363070 1014271519 1277376283 31348981 1982515722 1310244198 169145912 1670850582 1010014687 472070420 834994035 11603419 672788693 1068551050 785190699
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2053537866249135224) 1670850582 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1794317472495973735) 1010014687 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1179958948575517761) 472070420 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1486043478227289628) 834994035 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (36470029741321026) 11603419 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2306371740761468691) 672788693 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1524280567256981847) 1068551050 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (196776927394455558) 785190699 2147483647).mpr (by norm_num))
theorem SecondEncoder17N0_0 : naturalEval (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) (word 1616136201 0 0 0 0 0 0 0) = (word 1670850582 1010014687 472070420 834994035 11603419 672788693 1068551050 785190699) := by
  rw [natural_eval_four (n := 16),SecondEncoder17Double0,SecondEncoder17Twice0]
  have hl0 : laneCoefficients 16 0 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+0) = 0+4*j.val
    omega
  rw [hl0]
  rw [SecondEncoder17N1_0]
  have hl1 : laneCoefficients 16 1 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+1) = 1+4*j.val
    omega
  rw [hl1]
  rw [SecondEncoder17N1_1]
  have hl2 : laneCoefficients 16 2 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+2) = 2+4*j.val
    omega
  rw [hl2]
  rw [SecondEncoder17N1_2]
  have hl3 : laneCoefficients 16 3 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+3) = 3+4*j.val
    omega
  rw [hl3]
  rw [SecondEncoder17N1_3]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1163356090 0 0 0 0 0 0 0)*b) SecondEncoder17N0_0Even SecondEncoder17N0_0Odd) SecondEncoder17N0_0Join
theorem SecondEncoder17Actual : ConcreteProjection.secondEncoder FinalMessageValues
    (parentIndex (pinnedQueries ⟨17,by omega⟩)) = Second17Value := by
  unfold ConcreteProjection.secondEncoder
  change naturalEval FinalMessageValues (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine16X ⟨14647,by omega⟩)) = _
  rw [SecondEncoder17X]
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1616136201:ZMod AspisCircleGroupOrder.P) = (word 1616136201 0 0 0 0 0 0 0) from embedded_scalar_word 1616136201,Second17Value]
  simpa only [Nat.one_mul,Nat.zero_add] using SecondEncoder17N0_0
#print axioms SecondEncoder17X
#print axioms SecondEncoder17Actual
end AspisRefine.PinnedArithmetic
