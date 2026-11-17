import AspisPinnedSecondGeometry21
import AspisPinnedNaturalEvalCells
import AspisPinnedScalarHornerCells
import R1NaturalEmbedding
import AspisPinnedFinalCoordinates
import AspisPinnedSecondValue08
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 AspisCircleTensorBinding AspisCircleGroupOrder
open AspisRefine.Pinned
attribute [local irreducible] naturalEval FinalMessageValues word
theorem CirclePower1538498560 : (g^(1538498560:Nat)).val = (1169591311,74143777) := by
  exact circle_power_even 769249280 1296707027 390297643 1169591311 74143777 CirclePower769249280 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1529116863739823280) 1169591311 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1012203392599274722) 74143777 2147483647).mpr (by norm_num))
theorem SecondEncoder08X : AspisV5FriReleasedLineGeometry.storedLine16X ⟨59117,by omega⟩ = (1169591311:ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine16X AspisV5FriReleasedLineGeometry.storedLine16Point AspisV5FriReleasedLineGeometry.line16Point
  change AspisCircleGroupOrder.X (g^(1538498560:Int)) = _
  exact circle_nat_coordinate 1538498560 1169591311 74143777 CirclePower1538498560
theorem SecondEncoder08Double0 : doubledFactor ((word 1169591311 0 0 0 0 0 0 0)) 1 = (word 1540913263 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1169591311 : ZMod AspisCircleGroupOrder.P) 1 = 1540913263 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2735887669533397441) 1540913263 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1169591311:ZMod AspisCircleGroupOrder.P) = (word 1169591311 0 0 0 0 0 0 0) from embedded_scalar_word 1169591311,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1540913263:ZMod AspisCircleGroupOrder.P) = (word 1540913263 0 0 0 0 0 0 0) from embedded_scalar_word 1540913263] at hm
  exact hm
theorem SecondEncoder08Double1 : doubledFactor ((word 1540913263 0 0 0 0 0 0 0)) 1 = (word 1069478635 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1540913263 : ZMod AspisCircleGroupOrder.P) 1 = 1069478635 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4748827368178614337) 1069478635 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1540913263:ZMod AspisCircleGroupOrder.P) = (word 1540913263 0 0 0 0 0 0 0) from embedded_scalar_word 1540913263,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1069478635:ZMod AspisCircleGroupOrder.P) = (word 1069478635 0 0 0 0 0 0 0) from embedded_scalar_word 1069478635] at hm
  exact hm
theorem SecondEncoder08Double2 : doubledFactor ((word 1069478635 0 0 0 0 0 0 0)) 1 = (word 170422118 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1069478635 : ZMod AspisCircleGroupOrder.P) 1 = 170422118 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2287569101442926449) 170422118 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1069478635:ZMod AspisCircleGroupOrder.P) = (word 1069478635 0 0 0 0 0 0 0) from embedded_scalar_word 1069478635,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (170422118:ZMod AspisCircleGroupOrder.P) = (word 170422118 0 0 0 0 0 0 0) from embedded_scalar_word 170422118] at hm
  exact hm
theorem SecondEncoder08Double3 : doubledFactor ((word 170422118 0 0 0 0 0 0 0)) 1 = (word 1917842850 0 0 0 0 0 0 0) := by
  have h : doubledFactor (170422118 : ZMod AspisCircleGroupOrder.P) 1 = 1917842850 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (58087396607211847) 1917842850 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (170422118:ZMod AspisCircleGroupOrder.P) = (word 170422118 0 0 0 0 0 0 0) from embedded_scalar_word 170422118,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1917842850:ZMod AspisCircleGroupOrder.P) = (word 1917842850 0 0 0 0 0 0 0) from embedded_scalar_word 1917842850] at hm
  exact hm
theorem SecondEncoder08Double4 : doubledFactor ((word 1917842850 0 0 0 0 0 0 0)) 1 = (word 1736717311 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1917842850 : ZMod AspisCircleGroupOrder.P) 1 = 1736717311 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7356242394592244999) 1736717311 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1917842850:ZMod AspisCircleGroupOrder.P) = (word 1917842850 0 0 0 0 0 0 0) from embedded_scalar_word 1917842850,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1736717311:ZMod AspisCircleGroupOrder.P) = (word 1736717311 0 0 0 0 0 0 0) from embedded_scalar_word 1736717311] at hm
  exact hm
theorem SecondEncoder08Double5 : doubledFactor ((word 1736717311 0 0 0 0 0 0 0)) 1 = (word 1585301621 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1736717311 : ZMod AspisCircleGroupOrder.P) 1 = 1585301621 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6032374036654141441) 1585301621 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1736717311:ZMod AspisCircleGroupOrder.P) = (word 1736717311 0 0 0 0 0 0 0) from embedded_scalar_word 1736717311,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1585301621:ZMod AspisCircleGroupOrder.P) = (word 1585301621 0 0 0 0 0 0 0) from embedded_scalar_word 1585301621] at hm
  exact hm
theorem SecondEncoder08Twice0 : doubledFactor (word 1169591311 0 0 0 0 0 0 0) 2 = (word 1069478635 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder08Double0,SecondEncoder08Double1]
theorem SecondEncoder08Twice2 : doubledFactor (word 1069478635 0 0 0 0 0 0 0) 2 = (word 1917842850 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder08Double2,SecondEncoder08Double3]
theorem SecondEncoder08Twice4 : doubledFactor (word 1917842850 0 0 0 0 0 0 0) 2 = (word 1585301621 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder08Double4,SecondEncoder08Double5]
theorem SecondEncoder08N2_0Even : (word 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200) + (word 1917842850 0 0 0 0 0 0 0) * (word 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909) = (word 1046116065 1374005886 2093053334 926183312 2122953532 1529005169 240463541 671910299) := by
  exact scalar_horner_cells 1917842850 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909 1046116065 1374005886 2093053334 926183312 2122953532 1529005169 240463541 671910299
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1441438948157582517) 1046116065 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1549752712913093307) 1374005886 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3039524692934547041) 2093053334 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (68678847239582072) 926183312 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2611134194668042702) 2122953532 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2038903821614939135) 1529005169 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (414228084403071542) 240463541 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3530932627132104850) 671910299 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_0Odd : (word 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927) + (word 1917842850 0 0 0 0 0 0 0) * (word 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409) = (word 1307766833 1944183886 1852902697 167046573 784670788 243697877 1638985925 1546685963) := by
  exact scalar_horner_cells 1917842850 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409 1307766833 1944183886 1852902697 167046573 784670788 243697877 1638985925 1546685963
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2498710512944580671) 1307766833 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1792670484469396401) 1944183886 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1340275845519757722) 1852902697 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2199031337823493881) 167046573 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1145553838501624313) 784670788 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3413297292894640441) 243697877 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3302673161728166217) 1638985925 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2113994847957530577) 1546685963 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_0Join : (word 1046116065 1374005886 2093053334 926183312 2122953532 1529005169 240463541 671910299) + (word 1736717311 0 0 0 0 0 0 0) * (word 1307766833 1944183886 1852902697 167046573 784670788 243697877 1638985925 1546685963) = (word 411007530 944968686 644990584 499647941 2134200632 1828373083 1428261334 502301027) := by
  exact scalar_horner_cells 1736717311 1046116065 1374005886 2093053334 926183312 2122953532 1529005169 240463541 671910299 1307766833 1944183886 1852902697 167046573 784670788 243697877 1638985925 1546685963 411007530 944968686 644990584 499647941 2134200632 1828373083 1428261334 502301027
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2271221298668862128) 411007530 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3376497811957456432) 944968686 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3217968191571541101) 644990584 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (290112675998508515) 499647941 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1362751343078564600) 2134200632 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (423234323168853916) 1828373083 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2846455228673311216) 1428261334 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2686156287294715792) 502301027 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_0 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) (word 1917842850 0 0 0 0 0 0 0) = (word 411007530 944968686 644990584 499647941 2134200632 1828373083 1428261334 502301027) := by
  rw [natural_eval_four (n := 1),SecondEncoder08Double4,SecondEncoder08Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1736717311 0 0 0 0 0 0 0)*b) SecondEncoder08N2_0Even SecondEncoder08N2_0Odd) SecondEncoder08N2_0Join
theorem SecondEncoder08N2_4Even : (word 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626) + (word 1917842850 0 0 0 0 0 0 0) * (word 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860) = (word 1266687403 86858842 239632192 37570371 102539434 369068470 2049942252 418715268) := by
  exact scalar_horner_cells 1917842850 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860 1266687403 86858842 239632192 37570371 102539434 369068470 2049942252 418715268
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2737203022320311904) 1266687403 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3161992129231326764) 86858842 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4692316432836602) 239632192 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2909389844750586358) 37570371 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3836739554935501841) 102539434 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1205227121531413081) 369068470 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1787484249290624004) 2049942252 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (399081734242660626) 418715268 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_4Odd : (word 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811) + (word 1917842850 0 0 0 0 0 0 0) * (word 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635) = (word 220642012 1215857113 1094764318 1841277814 532133742 205236963 189083480 776019983) := by
  exact scalar_horner_cells 1917842850 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635 220642012 1215857113 1094764318 1841277814 532133742 205236963 189083480 776019983
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2414234741476986738) 220642012 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3720536939576983700) 1215857113 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3548695396807198667) 1094764318 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2562250545240852703) 1841277814 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (140619181800328865) 532133742 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3440066024408385341) 205236963 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1532804283307259032) 189083480 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (960105953273522561) 776019983 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_4Join : (word 1266687403 86858842 239632192 37570371 102539434 369068470 2049942252 418715268) + (word 1736717311 0 0 0 0 0 0 0) * (word 220642012 1215857113 1094764318 1841277814 532133742 205236963 189083480 776019983) = (word 73454197 882163892 1740068267 1055599108 671471918 610967766 1459987354 1532702772) := by
  exact scalar_horner_cells 1736717311 1266687403 86858842 239632192 37570371 102539434 369068470 2049942252 418715268 220642012 1215857113 1094764318 1841277814 532133742 205236963 189083480 776019983 73454197 882163892 1740068267 1055599108 671471918 610967766 1459987354 1532702772
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (383192803040957135) 73454197 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2111600095936441985) 882163892 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1901296142775341090) 1740068267 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3197779053971608525) 1055599108 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (924165881601147196) 671471918 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (356438586868234963) 610967766 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (328384554990064532) 1459987354 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1347727338576740981) 1532702772 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_4 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) (word 1917842850 0 0 0 0 0 0 0) = (word 73454197 882163892 1740068267 1055599108 671471918 610967766 1459987354 1532702772) := by
  rw [natural_eval_four (n := 1),SecondEncoder08Double4,SecondEncoder08Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1736717311 0 0 0 0 0 0 0)*b) SecondEncoder08N2_4Even SecondEncoder08N2_4Odd) SecondEncoder08N2_4Join
theorem SecondEncoder08N2_8Even : (word 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522) + (word 1917842850 0 0 0 0 0 0 0) * (word 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864) = (word 356212077 1675508739 1973739270 2112567918 1830862252 747135868 364316494 856339932) := by
  exact scalar_horner_cells 1917842850 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864 356212077 1675508739 1973739270 2112567918 1830862252 747135868 364316494 856339932
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3897096915255350126) 356212077 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2275529570888556502) 1675508739 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (707184002066548434) 1973739270 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (667380779355288542) 2112567918 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2413319657355547338) 1830862252 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2165454473805031614) 747135868 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (229122104473879712) 364316494 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2045714762897229922) 856339932 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_8Odd : (word 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772) + (word 1917842850 0 0 0 0 0 0 0) * (word 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549) = (word 2140388417 497804806 297460374 623913325 1171263406 437136248 1936596335 328199203) := by
  exact scalar_horner_cells 1917842850 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549 2140388417 497804806 297460374 623913325 1171263406 437136248 1936596335 328199203
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1440090026726344642) 2140388417 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3944642083082438623) 497804806 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2248946921711282167) 297460374 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (491400450114620727) 623913325 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2850940381157058902) 1171263406 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2157251466068097513) 437136248 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (211118296786929534) 1936596335 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (565664967670145422) 328199203 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_8Join : (word 356212077 1675508739 1973739270 2112567918 1830862252 747135868 364316494 856339932) + (word 1736717311 0 0 0 0 0 0 0) * (word 2140388417 497804806 297460374 623913325 1171263406 437136248 1936596335 328199203) = (word 932543190 1308788329 396306099 1986813725 984452489 977332273 869878273 1112533531) := by
  exact scalar_horner_cells 1736717311 356212077 1675508739 1973739270 2112567918 1830862252 747135868 364316494 856339932 2140388417 497804806 297460374 623913325 1171263406 437136248 1936596335 328199203 932543190 1308788329 396306099 1986813725 984452489 977332273 869878273 1112533531
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3717249616423998764) 932543190 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (864546225754705405) 1308788329 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (516604582836073584) 396306099 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1083561074203636993) 1986813725 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2034153434771883518) 984452489 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (759182089914324996) 977332273 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3363320379777971679) 869878273 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (569989238162843065) 1112533531 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_8 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) (word 1917842850 0 0 0 0 0 0 0) = (word 932543190 1308788329 396306099 1986813725 984452489 977332273 869878273 1112533531) := by
  rw [natural_eval_four (n := 1),SecondEncoder08Double4,SecondEncoder08Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1736717311 0 0 0 0 0 0 0)*b) SecondEncoder08N2_8Even SecondEncoder08N2_8Odd) SecondEncoder08N2_8Join
theorem SecondEncoder08N2_12Even : (word 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325) + (word 1917842850 0 0 0 0 0 0 0) * (word 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738) = (word 1757515180 377251946 1587365932 39854317 1479393284 1567835840 613323282 322982159) := by
  exact scalar_horner_cells 1917842850 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738 1757515180 377251946 1587365932 39854317 1479393284 1567835840 613323282 322982159
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1478442935375140260) 1757515180 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1513374001781226788) 377251946 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2290553437261786046) 1587365932 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (255095929597300770) 39854317 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3143959856468890202) 1479393284 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (344301246475460207) 1567835840 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3623323624892354250) 613323282 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3415278703120567625) 322982159 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_12Odd : (word 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223) + (word 1917842850 0 0 0 0 0 0 0) * (word 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288) = (word 1737357445 279766850 1430808145 1531978411 1816306768 803630240 1358243758 2085296065) := by
  exact scalar_horner_cells 1917842850 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288 1737357445 279766850 1430808145 1531978411 1816306768 803630240 1358243758 2085296065
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2010331365068879122) 1737357445 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1087249379955279912) 279766850 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (809342787908643933) 1430808145 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1644832190764738136) 1531978411 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (775830307402811701) 1816306768 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3117794006652496477) 803630240 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2647991601765681924) 1358243758 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3709657129013241023) 2085296065 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_12Join : (word 1757515180 377251946 1587365932 39854317 1479393284 1567835840 613323282 322982159) + (word 1736717311 0 0 0 0 0 0 0) * (word 1737357445 279766850 1430808145 1531978411 1816306768 803630240 1358243758 2085296065) = (word 1392626588 2118992979 1540992383 1696564707 907594913 81411743 1490658822 584137306) := by
  exact scalar_horner_cells 1736717311 1757515180 377251946 1587365932 39854317 1479393284 1567835840 613323282 322982159 1737357445 279766850 1430808145 1531978411 1816306768 803630240 1358243758 2085296065 1392626588 2118992979 1540992383 1696564707 907594913 81411743 1490658822 584137306
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3017298751883745575) 1392626588 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (485875931816192296) 2118992979 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2484909275728664027) 1540992383 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2660613426501827138) 1696564707 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3154411407551454132) 907594913 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1395678551018920480) 81411743 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2358885447689618020) 1490658822 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3621569774968663374) 584137306 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_12 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) (word 1917842850 0 0 0 0 0 0 0) = (word 1392626588 2118992979 1540992383 1696564707 907594913 81411743 1490658822 584137306) := by
  rw [natural_eval_four (n := 1),SecondEncoder08Double4,SecondEncoder08Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1736717311 0 0 0 0 0 0 0)*b) SecondEncoder08N2_12Even SecondEncoder08N2_12Odd) SecondEncoder08N2_12Join
theorem SecondEncoder08N1_0Even : (word 411007530 944968686 644990584 499647941 2134200632 1828373083 1428261334 502301027) + (word 1069478635 0 0 0 0 0 0 0) * (word 73454197 882163892 1740068267 1055599108 671471918 610967766 1459987354 1532702772) = (word 609711406 114411675 139068820 2007825049 1509146618 1105035610 161014848 1850610580) := by
  exact scalar_horner_cells 1069478635 411007530 944968686 644990584 499647941 2134200632 1828373083 1428261334 502301027 73454197 882163892 1740068267 1055599108 671471918 610967766 1459987354 1532702772 609711406 114411675 139068820 2007825049 1509146618 1105035610 161014848 1850610580
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (78557694753588625) 609711406 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (943455436007416106) 114411675 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1860965835642966129) 139068820 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1128940693630705521) 2007825049 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (718124872437672562) 1509146618 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (653416974239052493) 1105035610 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1561425283901443124) 161014848 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1639192868961577247) 1850610580 2147483647).mpr (by norm_num))
theorem SecondEncoder08N1_0Odd : (word 932543190 1308788329 396306099 1986813725 984452489 977332273 869878273 1112533531) + (word 1069478635 0 0 0 0 0 0 0) * (word 1392626588 2118992979 1540992383 1696564707 907594913 81411743 1490658822 584137306) = (word 1205047667 721888927 1634967834 79903513 1850769285 456612387 1632241899 128743960) := by
  exact scalar_horner_cells 1069478635 932543190 1308788329 396306099 1986813725 984452489 977332273 869878273 1112533531 1392626588 2118992979 1540992383 1696564707 907594913 81411743 1490658822 584137306 1205047667 721888927 1634967834 79903513 1850769285 456612387 1632241899 128743960
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1489384383331490570) 1205047667 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2266217720064291994) 721888927 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1648058430712543304) 1634967834 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1814439709018348670) 79903513 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (970653369672636244) 1850769285 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (87068120753943078) 456612387 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1594227763073146243) 1632241899 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (624722369785990841) 128743960 2147483647).mpr (by norm_num))
theorem SecondEncoder08N1_0Join : (word 609711406 114411675 139068820 2007825049 1509146618 1105035610 161014848 1850610580) + (word 170422118 0 0 0 0 0 0 0) * (word 1205047667 721888927 1634967834 79903513 1850769285 456612387 1632241899 128743960) = (word 1012891133 128730024 922897784 979312469 1557814552 262243411 23518051 1246955330) := by
  exact scalar_horner_cells 170422118 609711406 114411675 139068820 2007825049 1509146618 1105035610 161014848 1850610580 1205047667 721888927 1634967834 79903513 1850769285 456612387 1632241899 128743960 1012891133 128730024 922897784 979312469 1557814552 262243411 23518051 1246955330
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (205366776310810112) 1012891133 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (123025840014499061) 128730024 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (278634681271221232) 922897784 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (13617327928925583) 979312469 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (315412022988192248) 1557814552 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (77816851202611276) 262243411 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (278170121676936930) 23518051 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (21940820193517860) 1246955330 2147483647).mpr (by norm_num))
theorem SecondEncoder08N1_0 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) (word 1069478635 0 0 0 0 0 0 0) = (word 1012891133 128730024 922897784 979312469 1557814552 262243411 23518051 1246955330) := by
  rw [natural_eval_four (n := 4),SecondEncoder08Double2,SecondEncoder08Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+0) = 0+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder08N2_0]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+1) = 4+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder08N2_4]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+2) = 8+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder08N2_8]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+3) = 12+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder08N2_12]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 170422118 0 0 0 0 0 0 0)*b) SecondEncoder08N1_0Even SecondEncoder08N1_0Odd) SecondEncoder08N1_0Join
theorem SecondEncoder08N2_1Even : (word 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410) + (word 1917842850 0 0 0 0 0 0 0) * (word 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958) = (word 554346668 351835409 1453661941 1038576337 121164136 1169638886 1729264320 962419467) := by
  exact scalar_horner_cells 1917842850 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958 554346668 351835409 1453661941 1038576337 121164136 1169638886 1729264320 962419467
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2378674304549464401) 554346668 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1290780537843419378) 351835409 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2197565745945541159) 1453661941 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1997452310086068795) 1038576337 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1435618725383381544) 121164136 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2449208212276943389) 1169638886 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1568758645771454310) 1729264320 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (658635101660608710) 962419467 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_1Odd : (word 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642) + (word 1917842850 0 0 0 0 0 0 0) * (word 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752) = (word 955064222 2052605245 181072320 474070171 1793271632 1992823108 22465645 1603658485) := by
  exact scalar_horner_cells 1917842850 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752 955064222 2052605245 181072320 474070171 1793271632 1992823108 22465645 1603658485
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1125629532639791981) 955064222 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2642204273617815466) 2052605245 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (623570543361930634) 181072320 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3767838045004210976) 474070171 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2879268639578044459) 1793271632 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2608485567664597417) 1992823108 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1800251971699948842) 22465645 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3310758212138010842) 1603658485 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_1Join : (word 554346668 351835409 1453661941 1038576337 121164136 1169638886 1729264320 962419467) + (word 1736717311 0 0 0 0 0 0 0) * (word 955064222 2052605245 181072320 474070171 1793271632 1992823108 22465645 1603658485) = (word 537607208 706091078 1957667177 800800576 201529703 361804058 1267404001 847417886) := by
  exact scalar_horner_cells 1736717311 554346668 351835409 1453661941 1038576337 121164136 1169638886 1729264320 962419467 955064222 2052605245 181072320 474070171 1793271632 1992823108 22465645 1603658485 537607208 706091078 1957667177 800800576 201529703 361804058 1267404001 847417886
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1658676568018493710) 537607208 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3564795061992731604) 706091078 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (314471434140593461) 1957667177 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (823325873643006518) 800800576 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3114405886740785688) 201529703 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3460970390594061474) 361804058 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (39016476303544915) 1267404001 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2785101452793953302) 847417886 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_1 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) (word 1917842850 0 0 0 0 0 0 0) = (word 537607208 706091078 1957667177 800800576 201529703 361804058 1267404001 847417886) := by
  rw [natural_eval_four (n := 1),SecondEncoder08Double4,SecondEncoder08Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1736717311 0 0 0 0 0 0 0)*b) SecondEncoder08N2_1Even SecondEncoder08N2_1Odd) SecondEncoder08N2_1Join
theorem SecondEncoder08N2_5Even : (word 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055) + (word 1917842850 0 0 0 0 0 0 0) * (word 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331) = (word 1996616167 679286446 346255505 1234427266 1931092675 1824269253 1559852080 1604252425) := by
  exact scalar_horner_cells 1917842850 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331 1996616167 679286446 346255505 1234427266 1931092675 1824269253 1559852080 1604252425
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2619399659383029166) 1996616167 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (972735134853587911) 679286446 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1408715731231173012) 346255505 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2421945213805848788) 1234427266 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2170122466634923262) 1931092675 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (129113466075528127) 1824269253 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2977875973108817753) 1559852080 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3334130154989717405) 1604252425 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_5Odd : (word 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285) + (word 1917842850 0 0 0 0 0 0 0) * (word 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097) = (word 1335854247 1438461638 648748755 2062554360 1840969809 1694268467 1435095650 117244489) := by
  exact scalar_horner_cells 1917842850 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097 1335854247 1438461638 648748755 2062554360 1840969809 1694268467 1435095650 117244489
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3032000974630148866) 1335854247 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1624701713323981715) 1438461638 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1790292978258563806) 648748755 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3194974965321591645) 2062554360 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (368568688133022152) 1840969809 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (949207880557655328) 1694268467 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2039954516550030012) 1435095650 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4096754162657120735) 117244489 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_5Join : (word 1996616167 679286446 346255505 1234427266 1931092675 1824269253 1559852080 1604252425) + (word 1736717311 0 0 0 0 0 0 0) * (word 1335854247 1438461638 648748755 2062554360 1840969809 1694268467 1435095650 117244489) = (word 1708454616 1303308664 424464569 238179057 2035378087 837909738 870369786 1331926104) := by
  exact scalar_horner_cells 1736717311 1996616167 679286446 346255505 1234427266 1931092675 1824269253 1559852080 1604252425 1335854247 1438461638 648748755 2062554360 1840969809 1694268467 1435095650 117244489 1708454616 1303308664 424464569 238179057 2035378087 837909738 870369786 1331926104
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2320001197734385984) 1708454616 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2498201228603301864) 1303308664 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1126693193644453310) 424464569 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3582073863124953226) 238179057 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3197244138249756274) 2035378087 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2942465377944601490) 837909738 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2492355459855649230) 870369786 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (203620535269901504) 1331926104 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_5 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) (word 1917842850 0 0 0 0 0 0 0) = (word 1708454616 1303308664 424464569 238179057 2035378087 837909738 870369786 1331926104) := by
  rw [natural_eval_four (n := 1),SecondEncoder08Double4,SecondEncoder08Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1736717311 0 0 0 0 0 0 0)*b) SecondEncoder08N2_5Even SecondEncoder08N2_5Odd) SecondEncoder08N2_5Join
theorem SecondEncoder08N2_9Even : (word 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041) + (word 1917842850 0 0 0 0 0 0 0) * (word 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747) = (word 1295399146 208202908 585231297 585100117 1953278458 1836439269 517864042 638334432) := by
  exact scalar_horner_cells 1917842850 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747 1295399146 208202908 585231297 585100117 1953278458 1836439269 517864042 638334432
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1763155822911045416) 1295399146 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (958193758104489041) 208202908 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3713715871606006255) 585231297 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1296338161330610676) 585100117 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2072705493815866534) 1953278458 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1099957296381701179) 1836439269 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2500321541501755398) 517864042 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3014413125813371991) 638334432 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_9Odd : (word 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742) + (word 1917842850 0 0 0 0 0 0 0) * (word 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285) = (word 1840186046 76008731 605167304 1172816154 1261956193 1057610641 1167584649 1300425750) := by
  exact scalar_horner_cells 1917842850 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285 1840186046 76008731 605167304 1172816154 1261956193 1057610641 1167584649 1300425750
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3591225883832209642) 1840186046 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3271329010692103244) 76008731 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (637169602092253703) 605167304 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (499990516248026023) 1172816154 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3797158945694645374) 1261956193 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2466774372846821151) 1057610641 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3912047834656090106) 1167584649 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3428438071569966992) 1300425750 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_9Join : (word 1295399146 208202908 585231297 585100117 1953278458 1836439269 517864042 638334432) + (word 1736717311 0 0 0 0 0 0 0) * (word 1840186046 76008731 605167304 1172816154 1261956193 1057610641 1167584649 1300425750) = (word 549579627 1075875951 559694613 807543555 722543114 1875147209 124912376 1149577796) := by
  exact scalar_horner_cells 1736717311 1295399146 208202908 585231297 585100117 1953278458 1836439269 517864042 638334432 1840186046 76008731 605167304 1172816154 1261956193 1057610641 1167584649 1300425750 549579627 1075875951 559694613 807543555 722543114 1875147209 124912376 1149577796
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3195882962844241452) 549579627 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (132005679123045249) 1075875951 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1051004533493230841) 559694613 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2036850117857342011) 807543555 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2191661168060035481) 722543114 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1836770710358945620) 1875147209 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2027764472494022881) 124912376 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2258471912333492682) 1149577796 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_9 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) (word 1917842850 0 0 0 0 0 0 0) = (word 549579627 1075875951 559694613 807543555 722543114 1875147209 124912376 1149577796) := by
  rw [natural_eval_four (n := 1),SecondEncoder08Double4,SecondEncoder08Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1736717311 0 0 0 0 0 0 0)*b) SecondEncoder08N2_9Even SecondEncoder08N2_9Odd) SecondEncoder08N2_9Join
theorem SecondEncoder08N2_13Even : (word 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509) + (word 1917842850 0 0 0 0 0 0 0) * (word 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963) = (word 725744556 1396974983 51742392 1535281273 1802786332 1862324825 1450092334 145986864) := by
  exact scalar_horner_cells 1917842850 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963 725744556 1396974983 51742392 1535281273 1802786332 1862324825 1450092334 145986864
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3755489221864169618) 725744556 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3518188381859080740) 1396974983 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3194310918417454337) 51742392 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3633724559131631105) 1535281273 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3636826745556115660) 1802786332 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1270629910020125698) 1862324825 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (622182548640483256) 1450092334 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3116103322184341059) 145986864 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_13Odd : (word 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964) + (word 1917842850 0 0 0 0 0 0 0) * (word 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140) = (word 1096804919 1413949412 840104201 1391211474 1354423030 486933344 1465313393 2141541965) := by
  exact scalar_horner_cells 1917842850 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140 1096804919 1413949412 840104201 1391211474 1354423030 486933344 1465313393 2141541965
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (728675658899021034) 1096804919 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1084474203004829903) 1413949412 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2275481915243541387) 840104201 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2136236898574750602) 1391211474 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3926726903477422165) 1354423030 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2273592960357181919) 486933344 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (458049701353112804) 1465313393 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2164521820904061964) 2141541965 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_13Join : (word 725744556 1396974983 51742392 1535281273 1802786332 1862324825 1450092334 145986864) + (word 1736717311 0 0 0 0 0 0 0) * (word 1096804919 1413949412 840104201 1391211474 1354423030 486933344 1465313393 2141541965) = (word 2142237029 80714587 1539005948 2088022943 827666646 2141396910 1043650275 8701105) := by
  exact scalar_horner_cells 1736717311 725744556 1396974983 51742392 1535281273 1802786332 1862324825 1450092334 145986864 1096804919 1413949412 840104201 1391211474 1354423030 486933344 1465313393 2141541965 2142237029 80714587 1539005948 2088022943 827666646 2141396910 1043650275 8701105
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1904840090342997365) 2142237029 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2455630422095646115) 80714587 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1459023508972265903) 1539005948 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2416141051692907687) 2088022943 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2352249924420858662) 827666646 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (845665569690242809) 2141396910 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2544835137113338557) 1043650275 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3719253002994442979) 8701105 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_13 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) (word 1917842850 0 0 0 0 0 0 0) = (word 2142237029 80714587 1539005948 2088022943 827666646 2141396910 1043650275 8701105) := by
  rw [natural_eval_four (n := 1),SecondEncoder08Double4,SecondEncoder08Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1736717311 0 0 0 0 0 0 0)*b) SecondEncoder08N2_13Even SecondEncoder08N2_13Odd) SecondEncoder08N2_13Join
theorem SecondEncoder08N1_1Even : (word 537607208 706091078 1957667177 800800576 201529703 361804058 1267404001 847417886) + (word 1069478635 0 0 0 0 0 0 0) * (word 1708454616 1303308664 424464569 238179057 2035378087 837909738 870369786 1331926104) = (word 2132611408 1209652071 1214884353 793061106 555100619 450817185 1899286760 503341156) := by
  exact scalar_horner_cells 1069478635 537607208 706091078 1957667177 800800576 201529703 361804058 1267404001 847417886 1708454616 1303308664 424464569 238179057 2035378087 837909738 870369786 1331926104 2132611408 1209652071 1214884353 793061106 555100619 450817185 1899286760 503341156
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1827155711216736368) 2132611408 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1393860771664484718) 1209652071 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (453955789817650492) 1214884353 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (254727413566747771) 793061106 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2176793378395200948) 555100619 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (896126563211251688) 450817185 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (930841891943926111) 1899286760 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1424466512474205926) 503341156 2147483647).mpr (by norm_num))
theorem SecondEncoder08N1_1Odd : (word 549579627 1075875951 559694613 807543555 722543114 1875147209 124912376 1149577796) + (word 1069478635 0 0 0 0 0 0 0) * (word 2142237029 80714587 1539005948 2088022943 827666646 2141396910 1043650275 8701105) = (word 1828917615 545230523 1743442401 1879862732 2111096985 1663679609 227191194 1257580958) := by
  exact scalar_horner_cells 1069478635 549579627 1075875951 559694613 807543555 722543114 1875147209 124912376 1149577796 2142237029 80714587 1539005948 2088022943 827666646 2141396910 1043650275 8701105 1828917615 545230523 1743442401 1879862732 2111096985 1663679609 227191194 1257580958
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2291076734170955042) 1828917615 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (86322527405224696) 545230523 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1645933981083615593) 1743442401 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2233095927735866360) 1879862732 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (885171795521651324) 2111096985 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2290178246175165059) 1663679609 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1116161671649287001) 227191194 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (9305647047969471) 1257580958 2147483647).mpr (by norm_num))
theorem SecondEncoder08N1_1Join : (word 2132611408 1209652071 1214884353 793061106 555100619 450817185 1899286760 503341156) + (word 170422118 0 0 0 0 0 0 0) * (word 1828917615 545230523 1743442401 1879862732 2111096985 1663679609 227191194 1257580958) = (word 1524879804 664535605 509674719 1620621364 1656540526 1795101160 2065778338 2069711985) := by
  exact scalar_horner_cells 170422118 2132611408 1209652071 1214884353 793061106 555100619 450817185 1899286760 503341156 1828917615 545230523 1743442401 1879862732 2111096985 1663679609 227191194 1257580958 1524879804 664535605 509674719 1620621364 1656540526 1795101160 2065778338 2069711985
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (311688015728419978) 1524879804 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (92919341737559785) 664535605 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (297121147804309671) 509674719 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (320370189129767482) 1620621364 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (359777620042214849) 1656540526 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (283527803090009047) 1795101160 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (38718406371715652) 2065778338 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (214319610922170200) 2069711985 2147483647).mpr (by norm_num))
theorem SecondEncoder08N1_1 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) (word 1069478635 0 0 0 0 0 0 0) = (word 1524879804 664535605 509674719 1620621364 1656540526 1795101160 2065778338 2069711985) := by
  rw [natural_eval_four (n := 4),SecondEncoder08Double2,SecondEncoder08Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+0) = 1+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder08N2_1]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+1) = 5+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder08N2_5]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+2) = 9+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder08N2_9]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+3) = 13+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder08N2_13]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 170422118 0 0 0 0 0 0 0)*b) SecondEncoder08N1_1Even SecondEncoder08N1_1Odd) SecondEncoder08N1_1Join
theorem SecondEncoder08N2_2Even : (word 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473) + (word 1917842850 0 0 0 0 0 0 0) * (word 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432) = (word 1457703524 2073969503 1616514176 2104101029 127618893 1598290292 10416503 1376762179) := by
  exact scalar_horner_cells 1917842850 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432 1457703524 2073969503 1616514176 2104101029 127618893 1598290292 10416503 1376762179
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2323797377340880790) 1457703524 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3849298971135007061) 2073969503 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3817984834435916427) 1616514176 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3402577711371731928) 2104101029 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (337406969977365401) 127618893 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2469147941965373315) 1598290292 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1230547441577058485) 10416503 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2036140061548614673) 1376762179 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_2Odd : (word 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874) + (word 1917842850 0 0 0 0 0 0 0) * (word 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147) = (word 1071931474 1759879215 882113781 911054069 978288870 446882270 616221463 150469457) := by
  exact scalar_horner_cells 1917842850 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147 1071931474 1759879215 882113781 911054069 978288870 446882270 616221463 150469457
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3317161653506836076) 1071931474 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3789628120474497738) 1759879215 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (895737368738751533) 882113781 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3568113800605637571) 911054069 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1366861168208994027) 978288870 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1740488906682660605) 446882270 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1231298872480752509) 616221463 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2471927110774284824) 150469457 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_2Join : (word 1457703524 2073969503 1616514176 2104101029 127618893 1598290292 10416503 1376762179) + (word 1736717311 0 0 0 0 0 0 0) * (word 1071931474 1759879215 882113781 911054069 978288870 446882270 616221463 150469457) = (word 1451414796 223563137 1728132881 379370399 591051213 948225058 1672810841 1546191245) := by
  exact scalar_horner_cells 1736717311 1457703524 2073969503 1616514176 2104101029 127618893 1598290292 10416503 1376762179 1071931474 1759879215 882113781 911054069 978288870 446882270 616221463 150469457 1451414796 223563137 1728132881 379370399 591051213 948225058 1672810841 1546191245
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1861641948559249938) 1451414796 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3056412700033560368) 223563137 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1531982275350877067) 1728132881 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1582243374993389488) 379370399 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1699011215815247463) 591051213 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (776108175886266262) 948225058 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1070202482212262496) 1672810841 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (261322912125432306) 1546191245 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_2 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) (word 1917842850 0 0 0 0 0 0 0) = (word 1451414796 223563137 1728132881 379370399 591051213 948225058 1672810841 1546191245) := by
  rw [natural_eval_four (n := 1),SecondEncoder08Double4,SecondEncoder08Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1736717311 0 0 0 0 0 0 0)*b) SecondEncoder08N2_2Even SecondEncoder08N2_2Odd) SecondEncoder08N2_2Join
theorem SecondEncoder08N2_6Even : (word 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071) + (word 1917842850 0 0 0 0 0 0 0) * (word 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243) = (word 627634227 1012445439 1209590610 1668045419 247341779 582514089 750431278 613182589) := by
  exact scalar_horner_cells 1917842850 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243 627634227 1012445439 1209590610 1668045419 247341779 582514089 750431278 613182589
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2685737008417841418) 627634227 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (810643378748832072) 1012445439 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3352728013665620631) 1209590610 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (198026703630322162) 1668045419 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (205329645553004128) 247341779 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2262310467918481124) 582514089 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2115882047200324904) 750431278 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1542791886576171621) 613182589 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_6Odd : (word 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363) + (word 1917842850 0 0 0 0 0 0 0) * (word 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641) = (word 1799502020 1807846635 1596215093 1216236620 1410505411 1122576837 766518209 967145449) := by
  exact scalar_horner_cells 1917842850 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641 1799502020 1807846635 1596215093 1216236620 1410505411 1122576837 766518209 967145449
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3886729582910462167) 1799502020 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2588560325144525086) 1807846635 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1239554333175758595) 1596215093 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (367238130262927880) 1216236620 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2583944465414263593) 1410505411 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3831593186557431389) 1122576837 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4075471301137018020) 766518209 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2954840888244834213) 967145449 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_6Join : (word 627634227 1012445439 1209590610 1668045419 247341779 582514089 750431278 613182589) + (word 1736717311 0 0 0 0 0 0 0) * (word 1799502020 1807846635 1596215093 1216236620 1410505411 1122576837 766518209 967145449) = (word 628922618 780659417 1079038962 1748893494 128250352 1056705314 29665639 1225062688) := by
  exact scalar_horner_cells 1736717311 627634227 1012445439 1209590610 1668045419 247341779 582514089 750431278 613182589 1799502020 1807846635 1596215093 1216236620 1410505411 1122576837 766518209 967145449 628922618 780659417 1079038962 1748893494 128250352 1056705314 29665639 1225062688
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3125226309941102447) 628922618 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3139718547650043924) 780659417 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2772174385302165533) 1079038962 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2112259193894174239) 1748893494 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2449649164790211600) 128250352 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1949598626328039396) 1056705314 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1331225443517447277) 29665639 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1679658244146350228) 1225062688 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_6 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) (word 1917842850 0 0 0 0 0 0 0) = (word 628922618 780659417 1079038962 1748893494 128250352 1056705314 29665639 1225062688) := by
  rw [natural_eval_four (n := 1),SecondEncoder08Double4,SecondEncoder08Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1736717311 0 0 0 0 0 0 0)*b) SecondEncoder08N2_6Even SecondEncoder08N2_6Odd) SecondEncoder08N2_6Join
theorem SecondEncoder08N2_10Even : (word 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547) + (word 1917842850 0 0 0 0 0 0 0) * (word 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058) = (word 1632673682 771399004 1256516409 687896233 770312938 1926020710 1119120952 1507231731) := by
  exact scalar_horner_cells 1917842850 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058 1632673682 771399004 1256516409 687896233 770312938 1926020710 1119120952 1507231731
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2066572855725047154) 1632673682 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3577609425544686521) 771399004 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3102476933964267150) 1256516409 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (363183120115819626) 687896233 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2642244580603577349) 770312938 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2567433016071293171) 1926020710 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (436115199957247307) 1119120952 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2769152307155862847) 1507231731 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_10Odd : (word 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010) + (word 1917842850 0 0 0 0 0 0 0) * (word 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762) = (word 1536286061 1658839580 1419605116 132693938 1987184518 1932993266 984707594 1966697690) := by
  exact scalar_horner_cells 1917842850 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762 1536286061 1658839580 1419605116 132693938 1987184518 1932993266 984707594 1966697690
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1768785928273912465) 1536286061 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2541126068397938872) 1658839580 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2397025102934151481) 1419605116 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1734339503193425540) 132693938 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4054061949106532300) 1987184518 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2493311866382784277) 1932993266 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (191817060708155607) 984707594 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3891291179793785710) 1966697690 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_10Join : (word 1632673682 771399004 1256516409 687896233 770312938 1926020710 1119120952 1507231731) + (word 1736717311 0 0 0 0 0 0 0) * (word 1536286061 1658839580 1419605116 132693938 1987184518 1932993266 984707594 1966697690) = (word 2012928498 1869525566 709803833 1681216628 199316264 1923359037 365718728 1139714952) := by
  exact scalar_horner_cells 1736717311 1632673682 771399004 1256516409 687896233 770312938 1926020710 1119120952 1507231731 1536286061 1658839580 1419605116 132693938 1987184518 1932993266 984707594 1966697690 2012928498 1869525566 709803833 1681216628 199316264 1923359037 365718728 1139714952
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2668094598419375653) 2012928498 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2880935415529368384) 1869525566 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2465452780997879485) 709803833 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (230451859877256951) 1681216628 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3451177753332104036) 199316264 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3357062869034648436) 1923359037 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1710158725892080686) 365718728 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3415597925233943321) 1139714952 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_10 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) (word 1917842850 0 0 0 0 0 0 0) = (word 2012928498 1869525566 709803833 1681216628 199316264 1923359037 365718728 1139714952) := by
  rw [natural_eval_four (n := 1),SecondEncoder08Double4,SecondEncoder08Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1736717311 0 0 0 0 0 0 0)*b) SecondEncoder08N2_10Even SecondEncoder08N2_10Odd) SecondEncoder08N2_10Join
theorem SecondEncoder08N2_14Even : (word 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597) + (word 1917842850 0 0 0 0 0 0 0) * (word 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208) = (word 1300803795 1267953132 107233220 1647519239 62275466 2045583630 731753857 824560037) := by
  exact scalar_horner_cells 1917842850 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208 1300803795 1267953132 107233220 1647519239 62275466 2045583630 731753857 824560037
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1926484512755167721) 1300803795 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1961180630765299491) 1267953132 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3002634826018537173) 107233220 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2747577140390162515) 1647519239 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2794690930712823385) 62275466 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (304026168258782382) 2045583630 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3093945964457483924) 731753857 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1873284088142974397) 824560037 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_14Odd : (word 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824) + (word 1917842850 0 0 0 0 0 0 0) * (word 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825) = (word 265219587 515115267 56439168 1065708935 851555512 2035732316 1804721053 108621918) := by
  exact scalar_horner_cells 1917842850 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825 265219587 515115267 56439168 1065708935 851555512 2035732316 1804721053 108621918
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1639651503311192397) 265219587 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1804814795121888774) 515115267 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1962032229226388906) 56439168 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2689559768118260943) 1065708935 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2033259634765235965) 851555512 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1842310503216736276) 2035732316 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2954601113943287679) 1804721053 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3550072536281688074) 108621918 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_14Join : (word 1300803795 1267953132 107233220 1647519239 62275466 2045583630 731753857 824560037) + (word 1736717311 0 0 0 0 0 0 0) * (word 265219587 515115267 56439168 1065708935 851555512 2035732316 1804721053 108621918) = (word 1097283112 840209996 2043512209 988290570 160839327 1950756703 530198202 489937296) := by
  exact scalar_horner_cells 1736717311 1300803795 1267953132 107233220 1647519239 62275466 2045583630 731753857 824560037 265219587 515115267 56439168 1065708935 851555512 2035732316 1804721053 108621918 1097283112 840209996 2043512209 988290570 160839327 1950756703 530198202 489937296
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (460611449259974352) 1097283112 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (894609602627240169) 840209996 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (98018880191270468) 2043512209 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1850835157549393024) 988290570 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1478911199030143698) 160839327 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3535491555804905906) 1950756703 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3134290295003002340) 530198202 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (188645566169182535) 489937296 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_14 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) (word 1917842850 0 0 0 0 0 0 0) = (word 1097283112 840209996 2043512209 988290570 160839327 1950756703 530198202 489937296) := by
  rw [natural_eval_four (n := 1),SecondEncoder08Double4,SecondEncoder08Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1736717311 0 0 0 0 0 0 0)*b) SecondEncoder08N2_14Even SecondEncoder08N2_14Odd) SecondEncoder08N2_14Join
theorem SecondEncoder08N1_2Even : (word 1451414796 223563137 1728132881 379370399 591051213 948225058 1672810841 1546191245) + (word 1069478635 0 0 0 0 0 0 0) * (word 628922618 780659417 1079038962 1748893494 128250352 1056705314 29665639 1225062688) = (word 716625389 190010458 1429357714 1254429609 944261002 218309500 2142461837 22499969) := by
  exact scalar_horner_cells 1069478635 1451414796 223563137 1728132881 379370399 591051213 948225058 1672810841 1546191245 628922618 780659417 1079038962 1748893494 128250352 1056705314 29665639 1225062688 716625389 190010458 1429357714 1254429609 944261002 218309500 2142461837 22499969
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (672619304470681226) 716625389 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (834898567916618932) 190010458 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1154009117919709751) 1429357714 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1870404227102871089) 1254429609 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (137161011986280733) 944261002 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1130123757762191448) 218309500 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (31726768776933606) 2142461837 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1310178372897862125) 22499969 2147483647).mpr (by norm_num))
theorem SecondEncoder08N1_2Odd : (word 2012928498 1869525566 709803833 1681216628 199316264 1923359037 365718728 1139714952) + (word 1069478635 0 0 0 0 0 0 0) * (word 1097283112 840209996 2043512209 988290570 160839327 1950756703 530198202 489937296) = (word 1026408102 935418262 1333938508 1114667715 137363754 1262709660 1548365148 228366384) := by
  exact scalar_horner_cells 1069478635 2012928498 1869525566 709803833 1681216628 199316264 1923359037 365718728 1139714952 1097283112 840209996 2043512209 988290570 160839327 1950756703 530198202 489937296 1026408102 935418262 1333938508 1114667715 137363754 1262709660 1548365148 228366384
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1173520846843240618) 1026408102 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (898586641504961026) 935418262 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2185492648596958548) 1333938508 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1056955651468188578) 1114667715 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (172014224093594909) 137363754 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2086292617864899442) 1262709660 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (567035649720132998) 1548365148 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (523977471701385912) 228366384 2147483647).mpr (by norm_num))
theorem SecondEncoder08N1_2Join : (word 716625389 190010458 1429357714 1254429609 944261002 218309500 2142461837 22499969) + (word 170422118 0 0 0 0 0 0 0) * (word 1026408102 935418262 1333938508 1114667715 137363754 1262709660 1548365148 228366384) = (word 728083584 2014431247 1930606717 1519276267 522209918 870429342 614418753 2085441100) := by
  exact scalar_horner_cells 170422118 716625389 190010458 1429357714 1254429609 944261002 218309500 2142461837 22499969 1026408102 935418262 1333938508 1114667715 137363754 1262709660 1548365148 228366384 728083584 2014431247 1930606717 1519276267 522209918 870429342 614418753 2085441100
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (174922643391825425) 728083584 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (159415961615929374) 2014431247 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (227332627244477658) 1930606717 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (189964034110949979) 1519276267 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (23409822837371974) 522209918 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (215193654894569380) 870429342 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (263875670102005301) 614418753 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (38918682863781281) 2085441100 2147483647).mpr (by norm_num))
theorem SecondEncoder08N1_2 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) (word 1069478635 0 0 0 0 0 0 0) = (word 728083584 2014431247 1930606717 1519276267 522209918 870429342 614418753 2085441100) := by
  rw [natural_eval_four (n := 4),SecondEncoder08Double2,SecondEncoder08Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+0) = 2+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder08N2_2]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+1) = 6+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder08N2_6]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+2) = 10+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder08N2_10]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+3) = 14+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder08N2_14]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 170422118 0 0 0 0 0 0 0)*b) SecondEncoder08N1_2Even SecondEncoder08N1_2Odd) SecondEncoder08N1_2Join
theorem SecondEncoder08N2_3Even : (word 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197) + (word 1917842850 0 0 0 0 0 0 0) * (word 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545) = (word 629330102 1371190616 1318816844 1512982945 1538283022 733584630 620452678 1381498297) := by
  exact scalar_horner_cells 1917842850 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545 629330102 1371190616 1318816844 1512982945 1538283022 733584630 620452678 1381498297
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1449943169813993843) 629330102 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3622447570433846169) 1371190616 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3783089442497696944) 1318816844 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3971041053325547528) 1512982945 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1277432671885828496) 1538283022 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2749307841644501793) 733584630 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2057571808002928117) 620452678 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1856008806825476447) 1381498297 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_3Odd : (word 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592) + (word 1917842850 0 0 0 0 0 0 0) * (word 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735) = (word 1806498237 1105191862 275557300 2031879504 56236875 1534621904 2020657253 899681481) := by
  exact scalar_horner_cells 1917842850 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735 1806498237 1105191862 275557300 2031879504 56236875 1534621904 2020657253 899681481
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2365527241263473857) 1806498237 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1477353370239805846) 1105191862 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (568412795350407898) 275557300 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (250684572829142204) 2031879504 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3118609429068189129) 56236875 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (343911755185706234) 1534621904 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1930743585579861574) 2020657253 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3486743276534972342) 899681481 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_3Join : (word 629330102 1371190616 1318816844 1512982945 1538283022 733584630 620452678 1381498297) + (word 1736717311 0 0 0 0 0 0 0) * (word 1806498237 1105191862 275557300 2031879504 56236875 1534621904 2020657253 899681481) = (word 68723215 1664744580 1395120512 1633167024 1749249794 235196099 1840921950 1095954960) := by
  exact scalar_horner_cells 1736717311 629330102 1371190616 1318816844 1512982945 1538283022 733584630 620452678 1381498297 1806498237 1105191862 275557300 2031879504 56236875 1534621904 2020657253 899681481 68723215 1664744580 1395120512 1633167024 1749249794 235196099 1840921950 1095954960
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3137376761118210809) 68723215 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1919405840082913698) 1664744580 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (478565134401237144) 1395120512 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3528800309975876689) 1633167024 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (97667555867326147) 1749249794 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2665204427250164774) 235196099 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3509310431503259361) 1840921950 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1562492403820315888) 1095954960 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_3 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) (word 1917842850 0 0 0 0 0 0 0) = (word 68723215 1664744580 1395120512 1633167024 1749249794 235196099 1840921950 1095954960) := by
  rw [natural_eval_four (n := 1),SecondEncoder08Double4,SecondEncoder08Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1736717311 0 0 0 0 0 0 0)*b) SecondEncoder08N2_3Even SecondEncoder08N2_3Odd) SecondEncoder08N2_3Join
theorem SecondEncoder08N2_7Even : (word 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856) + (word 1917842850 0 0 0 0 0 0 0) * (word 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086) = (word 1436807591 420158249 944027289 1858102555 352420111 1369673019 386204551 1234541566) := by
  exact scalar_horner_cells 1917842850 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086 1436807591 420158249 944027289 1858102555 352420111 1369673019 386204551 1234541566
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2595020717940356727) 1436807591 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1403580155159777723) 420158249 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (128803746513781235) 944027289 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3106638624729753182) 1858102555 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (453127229634631534) 352420111 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2423269640120643439) 1369673019 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1597380147561820663) 386204551 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1475463795213192956) 1234541566 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_7Odd : (word 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752) + (word 1917842850 0 0 0 0 0 0 0) * (word 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067) = (word 315102069 773625896 307987963 1205577138 1956759724 1817673692 751348290 2045013472) := by
  exact scalar_horner_cells 1917842850 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067 315102069 773625896 307987963 1205577138 1956759724 1817673692 751348290 2045013472
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1731973728016116121) 315102069 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2750532115669246818) 773625896 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3867078379472045922) 307987963 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1094185525427633618) 1205577138 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1801367602126277656) 1956759724 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1417698820006749371) 1817673692 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1771742535729524060) 751348290 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1747968132114308702) 2045013472 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_7Join : (word 1436807591 420158249 944027289 1858102555 352420111 1369673019 386204551 1234541566) + (word 1736717311 0 0 0 0 0 0 0) * (word 315102069 773625896 307987963 1205577138 1956759724 1817673692 751348290 2045013472) = (word 290719696 1807828393 1583663173 208789107 136662550 1951599745 689011559 1612080030) := by
  exact scalar_horner_cells 1736717311 1436807591 420158249 944027289 1858102555 352420111 1369673019 386204551 1234541566 315102069 773625896 307987963 1205577138 1956759724 1817673692 751348290 2045013472 290719696 1807828393 1583663173 208789107 136662550 1951599745 689011559 1612080030
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (547243219401024050) 290719696 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1343569486241243905) 1807828393 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (534888027865754782) 1583663173 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2093746687168538473) 208789107 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3398338486490802275) 136662550 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3156785368015355231) 1951599745 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1304879582219452741) 689011559 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3551610299285155358) 1612080030 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_7 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) (word 1917842850 0 0 0 0 0 0 0) = (word 290719696 1807828393 1583663173 208789107 136662550 1951599745 689011559 1612080030) := by
  rw [natural_eval_four (n := 1),SecondEncoder08Double4,SecondEncoder08Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1736717311 0 0 0 0 0 0 0)*b) SecondEncoder08N2_7Even SecondEncoder08N2_7Odd) SecondEncoder08N2_7Join
theorem SecondEncoder08N2_11Even : (word 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563) + (word 1917842850 0 0 0 0 0 0 0) * (word 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138) = (word 1014600247 1493140413 2043108798 1140152969 1491074198 1206812698 1158473371 1189339556) := by
  exact scalar_horner_cells 1917842850 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138 1014600247 1493140413 2043108798 1140152969 1491074198 1206812698 1158473371 1189339556
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2569837488174909198) 1014600247 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2059444543464818672) 1493140413 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (998824708886383151) 2043108798 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3664883769065392587) 1140152969 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1148500062217660197) 1491074198 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2385987045365713651) 1206812698 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3874120140262317855) 1158473371 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3906755468603995863) 1189339556 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_11Odd : (word 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091) + (word 1917842850 0 0 0 0 0 0 0) * (word 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183) = (word 1549226290 1338849599 1716402782 268341719 1847791202 567899344 901799390 610433973) := by
  exact scalar_horner_cells 1917842850 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183 1549226290 1338849599 1716402782 268341719 1847791202 567899344 901799390 610433973
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2670713815040442641) 1549226290 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (887841784790039155) 1338849599 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (696058713667825394) 1716402782 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3235085761870292766) 268341719 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (153045865674807700) 1847791202 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3475520146559362686) 567899344 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (839759584694469653) 901799390 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (252027916918175641) 610433973 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_11Join : (word 1014600247 1493140413 2043108798 1140152969 1491074198 1206812698 1158473371 1189339556) + (word 1736717311 0 0 0 0 0 0 0) * (word 1549226290 1338849599 1716402782 268341719 1847791202 567899344 901799390 610433973) = (word 1662389226 1457039005 881383572 711054099 994233516 1483685194 105771133 1566768594) := by
  exact scalar_horner_cells 1736717311 1014600247 1493140413 2043108798 1140152969 1491074198 1206812698 1158473371 1189339556 1549226290 1338849599 1716402782 268341719 1847791202 567899344 901799390 610433973 1662389226 1457039005 881383572 711054099 994233516 1483685194 105771133 1566768594
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2690568117513906437) 1662389226 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2325203276901848702) 1457039005 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2980906426191068000) 881383572 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (466033709790950578) 711054099 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3209090969117972020) 994233516 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (986280622837156682) 1483685194 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1566170612820713661) 105771133 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1060151249320946159) 1566768594 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_11 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) (word 1917842850 0 0 0 0 0 0 0) = (word 1662389226 1457039005 881383572 711054099 994233516 1483685194 105771133 1566768594) := by
  rw [natural_eval_four (n := 1),SecondEncoder08Double4,SecondEncoder08Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1736717311 0 0 0 0 0 0 0)*b) SecondEncoder08N2_11Even SecondEncoder08N2_11Odd) SecondEncoder08N2_11Join
theorem SecondEncoder08N2_15Even : (word 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518) + (word 1917842850 0 0 0 0 0 0 0) * (word 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376) = (word 2145722651 672540490 1074537709 464760264 1901606626 1144610381 1561923447 98766328) := by
  exact scalar_horner_cells 1917842850 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376 2145722651 672540490 1074537709 464760264 1901606626 1144610381 1561923447 98766328
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3401279701430146399) 2145722651 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3550220934408065287) 672540490 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3116322450196748137) 1074537709 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1744619786916554976) 464760264 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3992565106214393155) 1901606626 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2013486900569353975) 1144610381 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2808735642767575832) 1561923447 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (180939606326077118) 98766328 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_15Odd : (word 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715) + (word 1917842850 0 0 0 0 0 0 0) * (word 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641) = (word 72590510 2007097250 998922911 1607926821 1233431466 5432869 1362787461 1242757809) := by
  exact scalar_horner_cells 1917842850 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641 72590510 2007097250 998922911 1607926821 1233431466 5432869 1362787461 1242757809
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (61808726224172867) 72590510 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3936145849010216971) 2007097250 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3017027277344806393) 998922911 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3673645427650998794) 1607926821 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (609709763686067217) 1233431466 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (420722723256630264) 5432869 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2253985168520574306) 1362787461 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2201115222670515565) 1242757809 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_15Join : (word 2145722651 672540490 1074537709 464760264 1901606626 1144610381 1561923447 98766328) + (word 1736717311 0 0 0 0 0 0 0) * (word 72590510 2007097250 998922911 1607926821 1233431466 5432869 1362787461 1242757809) = (word 1748802293 1881735460 34400792 1011494820 1070515210 687671033 1718520949 1290260139) := by
  exact scalar_horner_cells 1736717311 2145722651 672540490 1074537709 464760264 1901606626 1144610381 1561923447 98766328 72590510 2007097250 998922911 1607926821 1233431466 5432869 1362787461 1242757809 1748802293 1881735460 34400792 1011494820 1070515210 687671033 1718520949 1290260139
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (126069197477041261) 1748802293 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3485760539608035240) 1881735460 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1734846712962750030) 34400792 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2792514345316658595) 1011494820 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2142121780835914552) 1070515210 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (9435358785305640) 687671033 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2366776576294360818) 1718520949 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2158319000369497927) 1290260139 2147483647).mpr (by norm_num))
theorem SecondEncoder08N2_15 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) (word 1917842850 0 0 0 0 0 0 0) = (word 1748802293 1881735460 34400792 1011494820 1070515210 687671033 1718520949 1290260139) := by
  rw [natural_eval_four (n := 1),SecondEncoder08Double4,SecondEncoder08Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1736717311 0 0 0 0 0 0 0)*b) SecondEncoder08N2_15Even SecondEncoder08N2_15Odd) SecondEncoder08N2_15Join
theorem SecondEncoder08N1_3Even : (word 68723215 1664744580 1395120512 1633167024 1749249794 235196099 1840921950 1095954960) + (word 1069478635 0 0 0 0 0 0 0) * (word 290719696 1807828393 1583663173 208789107 136662550 1951599745 689011559 1612080030) = (word 1621074805 26644564 204822055 1588898914 146107513 415212383 726909324 556407993) := by
  exact scalar_horner_cells 1069478635 68723215 1664744580 1395120512 1633167024 1749249794 235196099 1840921950 1095954960 290719696 1807828393 1583663173 208789107 136662550 1951599745 689011559 1612080030 1621074805 26644564 204822055 1588898914 146107513 415212383 726909324 556407993
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (310918503714418175) 1621074805 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1933433843724628135) 26644564 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1693693929954929367) 204822055 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (223295490790395969) 1588898914 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (146157679178869044) 146107513 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2087194231584144174) 415212383 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (736883143459463915) 726909324 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1724085151091114010) 556407993 2147483647).mpr (by norm_num))
theorem SecondEncoder08N1_3Odd : (word 1662389226 1457039005 881383572 711054099 994233516 1483685194 105771133 1566768594) + (word 1069478635 0 0 0 0 0 0 0) * (word 1748802293 1881735460 34400792 1011494820 1070515210 687671033 1718520949 1290260139) = (word 1576220894 2082749170 1921242851 2034436763 1486170714 830715052 1265152387 901917838) := by
  exact scalar_horner_cells 1069478635 1662389226 1457039005 881383572 711054099 994233516 1483685194 105771133 1566768594 1748802293 1881735460 34400792 1011494820 1070515210 687671033 1718520949 1290260139 1576220894 2082749170 1921242851 2034436763 1486170714 830715052 1265152387 901917838
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1870306690864899281) 1576220894 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2012475872648936105) 2082749170 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (36790912952462492) 1921242851 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1081772100114224799) 2034436763 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1144893146531771866) 1486170714 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (735449479185565149) 830715052 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1837921438861195748) 1265152387 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1379905653819398859) 901917838 2147483647).mpr (by norm_num))
theorem SecondEncoder08N1_3Join : (word 1621074805 26644564 204822055 1588898914 146107513 415212383 726909324 556407993) + (word 170422118 0 0 0 0 0 0 0) * (word 1576220894 2082749170 1921242851 2034436763 1486170714 830715052 1265152387 901917838) = (word 1532312608 1631520439 1366809407 14394997 714667353 1700667972 2088126708 1145935423) := by
  exact scalar_horner_cells 170422118 1621074805 26644564 204822055 1588898914 146107513 415212383 726909324 556407993 1576220894 2082749170 1921242851 2034436763 1486170714 830715052 1265152387 901917838 1532312608 1631520439 1366809407 14394997 714667353 1700667972 2088126708 1145935423
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (268622904812408297) 1532312608 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (354946524840786624) 1631520439 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (327422276064600473) 1366809407 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (346713023676422948) 14394997 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (253276360935559765) 714667353 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (141572219031532519) 1700667972 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (215609950112204990) 2088126708 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (153706748770348877) 1145935423 2147483647).mpr (by norm_num))
theorem SecondEncoder08N1_3 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) (word 1069478635 0 0 0 0 0 0 0) = (word 1532312608 1631520439 1366809407 14394997 714667353 1700667972 2088126708 1145935423) := by
  rw [natural_eval_four (n := 4),SecondEncoder08Double2,SecondEncoder08Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+0) = 3+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder08N2_3]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+1) = 7+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder08N2_7]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+2) = 11+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder08N2_11]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+3) = 15+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder08N2_15]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 170422118 0 0 0 0 0 0 0)*b) SecondEncoder08N1_3Even SecondEncoder08N1_3Odd) SecondEncoder08N1_3Join
theorem SecondEncoder08N0_0Even : (word 1012891133 128730024 922897784 979312469 1557814552 262243411 23518051 1246955330) + (word 1169591311 0 0 0 0 0 0 0) * (word 1524879804 664535605 509674719 1620621364 1656540526 1795101160 2065778338 2069711985) = (word 529794675 457570078 795945562 362967174 1312630214 1335134291 255205632 454985916) := by
  exact scalar_horner_cells 1169591311 1012891133 128730024 922897784 979312469 1557814552 262243411 23518051 1246955330 1524879804 664535605 509674719 1620621364 1656540526 1795101160 2065778338 2069711985 529794675 457570078 795945562 362967174 1312630214 1335134291 255205632 454985916
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1783486170090674177) 529794675 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (777235069586858179) 457570078 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (596111123701664393) 795945562 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1895464666734680673) 362967174 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1937475407086784138) 1312630214 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2099534719364264171) 1335134291 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2416116394600339169) 255205632 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2420717155175517665) 454985916 2147483647).mpr (by norm_num))
theorem SecondEncoder08N0_0Odd : (word 728083584 2014431247 1930606717 1519276267 522209918 870429342 614418753 2085441100) + (word 1169591311 0 0 0 0 0 0 0) * (word 1532312608 1631520439 1366809407 14394997 714667353 1700667972 2088126708 1145935423) = (word 851699179 1887431277 1260900591 1729801922 1169984272 112210903 78922561 1543556106) := by
  exact scalar_horner_cells 1169591311 728083584 2014431247 1930606717 1519276267 522209918 870429342 614418753 2085441100 1532312608 1631520439 1366809407 14394997 714667353 1700667972 2088126708 1145935423 851699179 1887431277 1260900591 1729801922 1169984272 112210903 78922561 1543556106
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1792179512780632672) 851699179 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1908212131187736776) 1887431277 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1598608408150869294) 1260900591 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (16836264932347334) 1729801922 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (835868726846379701) 1169984272 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1989086483817620634) 112210903 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2442254854558252941) 78922561 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1340276115793350653) 1543556106 2147483647).mpr (by norm_num))
theorem SecondEncoder08N0_0Join : (word 529794675 457570078 795945562 362967174 1312630214 1335134291 255205632 454985916) + (word 1540913263 0 0 0 0 0 0 0) * (word 851699179 1887431277 1260900591 1729801922 1169984272 112210903 78922561 1543556106) = (word 570425125 877717184 1681535596 2143976683 599190620 2105302793 1981669021 1469045258) := by
  exact scalar_horner_cells 1540913263 529794675 457570078 795945562 362967174 1312630214 1335134291 255205632 454985916 851699179 1887431277 1260900591 1729801922 1169984272 112210903 78922561 1543556106 570425125 877717184 1681535596 2143976683 599190620 2105302793 1981669021 1469045258
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1312394561537105752) 570425125 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2908367888187896929) 877717184 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1942938444792383995) 1681535596 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2665474724335658660) 2143976683 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1802844283538829750) 599190620 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (172907270021040780) 2105302793 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (121612821250032175) 1981669021 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2378486076375019794) 1469045258 2147483647).mpr (by norm_num))
theorem SecondEncoder08N0_0 : naturalEval (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) (word 1169591311 0 0 0 0 0 0 0) = (word 570425125 877717184 1681535596 2143976683 599190620 2105302793 1981669021 1469045258) := by
  rw [natural_eval_four (n := 16),SecondEncoder08Double0,SecondEncoder08Twice0]
  have hl0 : laneCoefficients 16 0 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+0) = 0+4*j.val
    omega
  rw [hl0]
  rw [SecondEncoder08N1_0]
  have hl1 : laneCoefficients 16 1 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+1) = 1+4*j.val
    omega
  rw [hl1]
  rw [SecondEncoder08N1_1]
  have hl2 : laneCoefficients 16 2 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+2) = 2+4*j.val
    omega
  rw [hl2]
  rw [SecondEncoder08N1_2]
  have hl3 : laneCoefficients 16 3 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+3) = 3+4*j.val
    omega
  rw [hl3]
  rw [SecondEncoder08N1_3]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1540913263 0 0 0 0 0 0 0)*b) SecondEncoder08N0_0Even SecondEncoder08N0_0Odd) SecondEncoder08N0_0Join
theorem SecondEncoder08Actual : ConcreteProjection.secondEncoder FinalMessageValues
    (parentIndex (pinnedQueries ⟨8,by omega⟩)) = Second08Value := by
  unfold ConcreteProjection.secondEncoder
  change naturalEval FinalMessageValues (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine16X ⟨59117,by omega⟩)) = _
  rw [SecondEncoder08X]
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1169591311:ZMod AspisCircleGroupOrder.P) = (word 1169591311 0 0 0 0 0 0 0) from embedded_scalar_word 1169591311,Second08Value]
  simpa only [Nat.one_mul,Nat.zero_add] using SecondEncoder08N0_0
#print axioms SecondEncoder08X
#print axioms SecondEncoder08Actual
end AspisRefine.PinnedArithmetic
