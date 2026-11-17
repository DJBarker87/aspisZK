import AspisPinnedSecondEncoder18
import AspisPinnedNaturalEvalCells
import AspisPinnedScalarHornerCells
import R1NaturalEmbedding
import AspisPinnedFinalCoordinates
import AspisPinnedSecondValue19
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 AspisCircleTensorBinding AspisCircleGroupOrder
open AspisRefine.Pinned
attribute [local irreducible] naturalEval FinalMessageValues word
theorem CirclePower1782751232 : (g^(1782751232:Nat)).val = (1190461818,1222566384) := by
  exact circle_power_even 891375616 408230653 1189719168 1190461818 1222566384 CirclePower891375616 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1248779432657805815) 1190461818 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (971359665678513408) 1222566384 2147483647).mpr (by norm_num))
theorem SecondEncoder19X : AspisV5FriReleasedLineGeometry.storedLine16X ⟨41259,by omega⟩ = (1190461818:ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine16X AspisV5FriReleasedLineGeometry.storedLine16Point AspisV5FriReleasedLineGeometry.line16Point
  change AspisCircleGroupOrder.X (g^(1782751232:Int)) = _
  exact circle_nat_coordinate 1782751232 1190461818 1222566384 CirclePower1782751232
theorem SecondEncoder19Double0 : doubledFactor ((word 1190461818 0 0 0 0 0 0 0)) 1 = (word 1706555761 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1190461818 : ZMod AspisCircleGroupOrder.P) 1 = 1706555761 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2834398680231730247) 1706555761 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1190461818:ZMod AspisCircleGroupOrder.P) = (word 1190461818 0 0 0 0 0 0 0) from embedded_scalar_word 1190461818,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1706555761:ZMod AspisCircleGroupOrder.P) = (word 1706555761 0 0 0 0 0 0 0) from embedded_scalar_word 1706555761] at hm
  exact hm
theorem SecondEncoder19Double1 : doubledFactor ((word 1706555761 0 0 0 0 0 0 0)) 1 = (word 450937833 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1706555761 : ZMod AspisCircleGroupOrder.P) 1 = 450937833 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5824665130804578241) 450937833 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1706555761:ZMod AspisCircleGroupOrder.P) = (word 1706555761 0 0 0 0 0 0 0) from embedded_scalar_word 1706555761,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (450937833:ZMod AspisCircleGroupOrder.P) = (word 450937833 0 0 0 0 0 0 0) from embedded_scalar_word 450937833] at hm
  exact hm
theorem SecondEncoder19Double2 : doubledFactor ((word 450937833 0 0 0 0 0 0 0)) 1 = (word 245581996 0 0 0 0 0 0 0) := by
  have h : doubledFactor (450937833 : ZMod AspisCircleGroupOrder.P) 1 = 245581996 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (406689858461471777) 245581996 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (450937833:ZMod AspisCircleGroupOrder.P) = (word 450937833 0 0 0 0 0 0 0) from embedded_scalar_word 450937833,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (245581996:ZMod AspisCircleGroupOrder.P) = (word 245581996 0 0 0 0 0 0 0) from embedded_scalar_word 245581996] at hm
  exact hm
theorem SecondEncoder19Double3 : doubledFactor ((word 245581996 0 0 0 0 0 0 0)) 1 = (word 1655404416 0 0 0 0 0 0 0) := by
  have h : doubledFactor (245581996 : ZMod AspisCircleGroupOrder.P) 1 = 1655404416 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (120621033518688031) 1655404416 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (245581996:ZMod AspisCircleGroupOrder.P) = (word 245581996 0 0 0 0 0 0 0) from embedded_scalar_word 245581996,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1655404416:ZMod AspisCircleGroupOrder.P) = (word 1655404416 0 0 0 0 0 0 0) from embedded_scalar_word 1655404416] at hm
  exact hm
theorem SecondEncoder19Double4 : doubledFactor ((word 1655404416 0 0 0 0 0 0 0)) 1 = (word 1370450267 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1655404416 : ZMod AspisCircleGroupOrder.P) 1 = 1370450267 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5480727561024602111) 1370450267 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1655404416:ZMod AspisCircleGroupOrder.P) = (word 1655404416 0 0 0 0 0 0 0) from embedded_scalar_word 1655404416,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1370450267:ZMod AspisCircleGroupOrder.P) = (word 1370450267 0 0 0 0 0 0 0) from embedded_scalar_word 1370450267] at hm
  exact hm
theorem SecondEncoder19Double5 : doubledFactor ((word 1370450267 0 0 0 0 0 0 0)) 1 = (word 2144170020 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1370450267 : ZMod AspisCircleGroupOrder.P) 1 = 2144170020 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3756267868640742577) 2144170020 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1370450267:ZMod AspisCircleGroupOrder.P) = (word 1370450267 0 0 0 0 0 0 0) from embedded_scalar_word 1370450267,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (2144170020:ZMod AspisCircleGroupOrder.P) = (word 2144170020 0 0 0 0 0 0 0) from embedded_scalar_word 2144170020] at hm
  exact hm
theorem SecondEncoder19Twice0 : doubledFactor (word 1190461818 0 0 0 0 0 0 0) 2 = (word 450937833 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder19Double0,SecondEncoder19Double1]
theorem SecondEncoder19Twice2 : doubledFactor (word 450937833 0 0 0 0 0 0 0) 2 = (word 1655404416 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder19Double2,SecondEncoder19Double3]
theorem SecondEncoder19Twice4 : doubledFactor (word 1655404416 0 0 0 0 0 0 0) 2 = (word 2144170020 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder19Double4,SecondEncoder19Double5]
theorem SecondEncoder19N2_0Even : (word 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200) + (word 1655404416 0 0 0 0 0 0 0) * (word 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909) = (word 738629735 1572464879 1671463672 1730117403 1426710113 1120862523 1127881525 19940406) := by
  exact scalar_horner_cells 1655404416 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909 738629735 1572464879 1671463672 1730117403 1426710113 1120862523 1127881525 19940406
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1244191827548837031) 738629735 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1337683890459449373) 1572464879 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2623594837081767875) 1671463672 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (59280804621731828) 1730117403 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2253825477405538744) 1426710113 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1759899352764394229) 1120862523 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (357544936600344770) 1127881525 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3047758299930338344) 19940406 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_0Odd : (word 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927) + (word 1655404416 0 0 0 0 0 0 0) * (word 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409) = (word 437988134 965415344 2099126632 309690695 1887013174 1913558650 1706238381 997630076) := by
  exact scalar_horner_cells 1655404416 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409 437988134 965415344 2099126632 309690695 1887013174 1913558650 1706238381 997630076
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2156785900204214387) 437988134 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1547360690599651581) 965415344 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1156871926891810722) 2099126632 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1898114951412094539) 309690695 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (988795762530302003) 1887013174 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2946220234849677079) 1913558650 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2850733956973949649) 1706238381 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1824714890905993071) 997630076 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_0Join : (word 738629735 1572464879 1671463672 1730117403 1426710113 1120862523 1127881525 19940406) + (word 1370450267 0 0 0 0 0 0 0) * (word 437988134 965415344 2099126632 309690695 1887013174 1913558650 1706238381 997630076) = (word 772046041 1215512368 1190826562 188430848 1396037157 166072742 1709228705 1659157241) := by
  exact scalar_horner_cells 1370450267 738629735 1572464879 1671463672 1730117403 1426710113 1120862523 1127881525 19940406 437988134 965415344 2099126632 309690695 1887013174 1913558650 1706238381 997630076 772046041 1215512368 1190826562 188430848 1396037157 166072742 1709228705 1659157241
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (600240955921761513) 772046041 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1323053717523161727) 1215512368 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2876748654962674416) 1190826562 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (424415697380282968) 188430848 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2586057709567527571) 1396037157 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2622436963933522073) 166072742 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2338314845934979252) 1709228705 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1367202404041370698) 1659157241 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_0 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) (word 1655404416 0 0 0 0 0 0 0) = (word 772046041 1215512368 1190826562 188430848 1396037157 166072742 1709228705 1659157241) := by
  rw [natural_eval_four (n := 1),SecondEncoder19Double4,SecondEncoder19Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1370450267 0 0 0 0 0 0 0)*b) SecondEncoder19N2_0Even SecondEncoder19N2_0Odd) SecondEncoder19N2_0Join
theorem SecondEncoder19N2_4Even : (word 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626) + (word 1655404416 0 0 0 0 0 0 0) * (word 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860) = (word 2127559359 2014363150 1591323097 359642291 1989041258 295661020 98514700 1453130969) := by
  exact scalar_horner_cells 1655404416 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860 2127559359 2014363150 1591323097 359642291 1989041258 295661020 98514700 1453130969
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2362642992805471278) 2127559359 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2729303777202921320) 2014363150 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4050218026590860) 1591323097 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2511267697136505694) 359642291 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3311718477016018841) 1989041258 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1040303328010936609) 295661020 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1542884141958978852) 98514700 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (344471219691415386) 1453130969 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_4Odd : (word 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811) + (word 1655404416 0 0 0 0 0 0 0) * (word 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635) = (word 1534844115 2066409210 1168368908 1445636346 1750686078 1795207836 2112602072 528058676) := by
  exact scalar_horner_cells 1655404416 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635 1534844115 2066409210 1168368908 1445636346 1750686078 1795207836 2112602072 528058676
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2083869829233972144) 1534844115 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3211417077231937880) 2066409210 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3063090404457927695) 1168368908 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2211631087368016759) 1445636346 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (121376793238891109) 1750686078 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2969325921822465593) 1795207836 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1323054691230343522) 2112602072 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (828724645111338971) 528058676 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_4Join : (word 2127559359 2014363150 1591323097 359642291 1989041258 295661020 98514700 1453130969) + (word 1370450267 0 0 0 0 0 0 0) * (word 1534844115 2066409210 1168368908 1445636346 1750686078 1795207836 2112602072 528058676) = (word 1124648227 646796064 1689462644 164324287 29320419 487455582 1197457456 850995514) := by
  exact scalar_horner_cells 1370450267 2127559359 2014363150 1591323097 359642291 1989041258 295661020 98514700 1453130969 1534844115 2066409210 1168368908 1445636346 1750686078 1795207836 2112602072 528058676 1124648227 646796064 1689462644 164324287 29320419 487455582 1197457456 850995514
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2103427529332688064) 1124648227 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2831911055590122220) 646796064 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1601191483514421533) 1689462644 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1981172716720246673) 164324287 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2399228205017324084) 29320419 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2460243058462353232) 487455582 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2895216073735667924) 1197457456 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (723678154968997461) 850995514 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_4 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) (word 1655404416 0 0 0 0 0 0 0) = (word 1124648227 646796064 1689462644 164324287 29320419 487455582 1197457456 850995514) := by
  rw [natural_eval_four (n := 1),SecondEncoder19Double4,SecondEncoder19Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1370450267 0 0 0 0 0 0 0)*b) SecondEncoder19N2_4Even SecondEncoder19N2_4Odd) SecondEncoder19N2_4Join
theorem SecondEncoder19N2_8Even : (word 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522) + (word 1655404416 0 0 0 0 0 0 0) * (word 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864) = (word 451674901 1762065567 1264118952 748474831 1887838200 1006388103 653388190 601184510) := by
  exact scalar_horner_cells 1655404416 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864 451674901 1762065567 1264118952 748474831 1887838200 1006388103 653388190 601184510
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3363816510359251070) 451674901 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1964145133649847664) 1762065567 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (610412641556868744) 1264118952 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (576056108882309594) 748474831 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2083079965774246806) 1887838200 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1869132759769499352) 1006388103 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (197768938006031876) 653388190 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1765778282001906946) 601184510 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_8Odd : (word 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772) + (word 1655404416 0 0 0 0 0 0 0) * (word 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549) = (word 1735893404 1967369636 1711057510 341041377 1885509781 1091296671 2086021263 473300884) := by
  exact scalar_horner_cells 1655404416 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549 1735893404 1967369636 1711057510 341041377 1885509781 1091296671 2086021263 473300884
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1243027492977468358) 1735893404 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3404855577204144493) 1967369636 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1941200065399593997) 1711057510 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (424157003062841289) 341041377 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2460816483091313018) 1885509781 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1862052255014662221) 1091296671 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (182228779253848152) 2086021263 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (488259132360013156) 473300884 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_8Join : (word 451674901 1762065567 1264118952 748474831 1887838200 1006388103 653388190 601184510) + (word 1370450267 0 0 0 0 0 0 0) * (word 1735893404 1967369636 1711057510 341041377 1885509781 1091296671 2086021263 473300884) = (word 191295623 1010794714 819788834 1165097601 247128524 827189262 2018436416 1829223265) := by
  exact scalar_horner_cells 1370450267 451674901 1762065567 1264118952 748474831 1887838200 1006388103 653388190 601184510 1735893404 1967369636 1711057510 341041377 1885509781 1091296671 2086021263 473300884 191295623 1010794714 819788834 1165097601 247128524 827189262 2018436416 1829223265
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2378955579447013769) 191295623 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2696182244705958379) 1010794714 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2344919222695974122) 819788834 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (467380246916172490) 1165097601 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2583997384690399727) 247128524 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1495567815154549260) 827189262 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2858788397499415411) 2018436416 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (648635323450320538) 1829223265 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_8 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) (word 1655404416 0 0 0 0 0 0 0) = (word 191295623 1010794714 819788834 1165097601 247128524 827189262 2018436416 1829223265) := by
  rw [natural_eval_four (n := 1),SecondEncoder19Double4,SecondEncoder19Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1370450267 0 0 0 0 0 0 0)*b) SecondEncoder19N2_8Even SecondEncoder19N2_8Odd) SecondEncoder19N2_8Join
theorem SecondEncoder19N2_12Even : (word 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325) + (word 1655404416 0 0 0 0 0 0 0) * (word 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738) = (word 1876208132 1422887271 1310086052 1127034155 433230513 936617223 1059088443 2027250928) := by
  exact scalar_horner_cells 1655404416 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738 1876208132 1422887271 1310086052 1127034155 433230513 936617223 1059088443 2027250928
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1276132173306999582) 1876208132 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1306283257721902592) 1422887271 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1977113127664621520) 1310086052 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (220188493808182434) 1127034155 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2713739048224050206) 433230513 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (297186917065425197) 936617223 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3127506474147914520) 1059088443 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2947930508119709333) 2027250928 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_12Odd : (word 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223) + (word 1655404416 0 0 0 0 0 0 0) * (word 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288) = (word 788514805 2078064099 1663087425 1936448919 1084884775 1145142532 1760427261 2077643418) := by
  exact scalar_horner_cells 1655404416 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288 788514805 2078064099 1663087425 1936448919 1084884775 1145142532 1760427261 2077643418
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1735236763319152300) 788514805 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (938469711087174510) 2078064099 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (698591975518824411) 1663087425 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1419752652010678928) 1936448919 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (669665357330629879) 1084884775 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2691153744377131231) 1145142532 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2285639301213293394) 1760427261 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3202026064682848031) 2077643418 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_12Join : (word 1876208132 1422887271 1310086052 1127034155 433230513 936617223 1059088443 2027250928) + (word 1370450267 0 0 0 0 0 0 0) * (word 788514805 2078064099 1663087425 1936448919 1084884775 1145142532 1760427261 2077643418) = (word 1631420423 1449234945 1307393659 323571596 924799684 1017951303 1768325376 1714634983) := by
  exact scalar_horner_cells 1370450267 1876208132 1422887271 1310086052 1127034155 433230513 936617223 1059088443 2027250928 788514805 2078064099 1663087425 1936448919 1084884775 1145142532 1760427261 2077643418 1631420423 1449234945 1307393659 323571596 924799684 1017951303 1768325376 1714634983
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1080620326921911067) 1631420423 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2847883500740551704) 1449234945 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2279178606945678527) 1307393659 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2653806939202445528) 323571596 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1486780629996215438) 924799684 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1569360889669073267) 1017951303 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2412578010930617130) 1768325376 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2847306978956143534) 1714634983 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_12 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) (word 1655404416 0 0 0 0 0 0 0) = (word 1631420423 1449234945 1307393659 323571596 924799684 1017951303 1768325376 1714634983) := by
  rw [natural_eval_four (n := 1),SecondEncoder19Double4,SecondEncoder19Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1370450267 0 0 0 0 0 0 0)*b) SecondEncoder19N2_12Even SecondEncoder19N2_12Odd) SecondEncoder19N2_12Join
theorem SecondEncoder19N1_0Even : (word 772046041 1215512368 1190826562 188430848 1396037157 166072742 1709228705 1659157241) + (word 450937833 0 0 0 0 0 0 0) * (word 1124648227 646796064 1689462644 164324287 29320419 487455582 1197457456 850995514) = (word 2044530865 159231622 1203506815 293733126 155157468 645025843 1684538921 423173326) := by
  exact scalar_horner_cells 450937833 772046041 1215512368 1190826562 188430848 1396037157 166072742 1709228705 1659157241 1124648227 646796064 1689462644 164324287 29320419 487455582 1197457456 850995514 2044530865 159231622 1203506815 293733126 155157468 645025843 1684538921 423173326
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (507146435142718132) 2044530865 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (291664816708601680) 159231622 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (761842624810637014) 1203506815 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (74100038077480919) 293733126 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (13221687602549184) 155157468 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (219812163996906548) 645025843 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (539978872027561553) 1684538921 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (383746074635038403) 423173326 2147483647).mpr (by norm_num))
theorem SecondEncoder19N1_0Odd : (word 191295623 1010794714 819788834 1165097601 247128524 827189262 2018436416 1829223265) + (word 450937833 0 0 0 0 0 0 0) * (word 1631420423 1449234945 1307393659 323571596 924799684 1017951303 1768325376 1714634983) = (word 896600668 440903521 241144377 22005478 1968941614 2024649060 1895773480 1370726893) := by
  exact scalar_horner_cells 450937833 191295623 1010794714 819788834 1165097601 247128524 827189262 2018436416 1829223265 1631420423 1449234945 1307393659 323571596 924799684 1017951303 1768325376 1714634983 896600668 440903521 241144377 22005478 1968941614 2024649060 1895773480 1370726893
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (735669190450858982) 896600668 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (653514866616968899) 440903521 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (589553264287189781) 241144377 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (145910675485689069) 22005478 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (417027165709173296) 1968941614 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (459032755501535661) 2024649060 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (797404815110786624) 1895773480 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (773193785449235104) 1370726893 2147483647).mpr (by norm_num))
theorem SecondEncoder19N1_0Join : (word 2044530865 159231622 1203506815 293733126 155157468 645025843 1684538921 423173326) + (word 245581996 0 0 0 0 0 0 0) * (word 896600668 440903521 241144377 22005478 1968941614 2024649060 1895773480 1370726893) = (word 1399484398 1014614059 184688295 463780773 392726205 226660478 741805055 481521379) := by
  exact scalar_horner_cells 245581996 2044530865 159231622 1203506815 293733126 155157468 645025843 1684538921 423173326 896600668 440903521 241144377 22005478 1968941614 2024649060 1895773480 1370726893 1399484398 1014614059 184688295 463780773 392726205 226660478 741805055 481521379
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (220188983706904193) 1399484398 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (108277966889839538) 1014614059 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (59220718631343307) 184688295 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5404149503907214) 463780773 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (483536611728739012) 392726205 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (497217357999349603) 226660478 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (465567836866805001) 741805055 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (336625846776991754) 481521379 2147483647).mpr (by norm_num))
theorem SecondEncoder19N1_0 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) (word 450937833 0 0 0 0 0 0 0) = (word 1399484398 1014614059 184688295 463780773 392726205 226660478 741805055 481521379) := by
  rw [natural_eval_four (n := 4),SecondEncoder19Double2,SecondEncoder19Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+0) = 0+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder19N2_0]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+1) = 4+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder19N2_4]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+2) = 8+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder19N2_8]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+3) = 12+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder19N2_12]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 245581996 0 0 0 0 0 0 0)*b) SecondEncoder19N1_0Even SecondEncoder19N1_0Odd) SecondEncoder19N1_0Join
theorem SecondEncoder19N2_1Even : (word 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410) + (word 1655404416 0 0 0 0 0 0 0) * (word 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958) = (word 1890997588 328229877 138075891 70695731 119528406 1250338169 877968629 1473051161) := by
  exact scalar_horner_cells 1655404416 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958 1890997588 328229877 138075891 70695731 119528406 1250338169 877968629 1473051161
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2053175497931203803) 1890997588 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1114149578357334446) 328229877 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1896849911573704975) 138075891 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1724120083721887497) 70695731 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1239168046635616842) 119528406 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2114057515528969537) 1250338169 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1354089043477879638) 877968629 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (568507193486572938) 1473051161 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_1Odd : (word 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642) + (word 1655404416 0 0 0 0 0 0 0) * (word 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752) = (word 960283577 132421411 296058829 538234889 2078549820 1178624441 802100022 2064795071) := by
  exact scalar_horner_cells 1655404416 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752 960283577 132421411 296058829 538234889 2078549820 1178624441 802100022 2064795071
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (971597907252028781) 960283577 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2280643913319949318) 132421411 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (538240884206276950) 296058829 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3252245479329642488) 538234889 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2485268290434843277) 2078549820 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2251539289689176989) 1178624441 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1553904723796290300) 802100022 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2857712645677580474) 2064795071 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_1Join : (word 1890997588 328229877 138075891 70695731 119528406 1250338169 877968629 1473051161) + (word 1370450267 0 0 0 0 0 0 0) * (word 960283577 132421411 296058829 538234889 2078549820 1178624441 802100022 2064795071) = (word 781495587 214298896 1960856444 412123624 1113952997 785008364 2017347013 16929898) := by
  exact scalar_horner_cells 1370450267 1890997588 328229877 138075891 70695731 119528406 1250338169 877968629 1473051161 960283577 132421411 296058829 538234889 2078549820 1178624441 802100022 2064795071 781495587 214298896 1960856444 412123624 1113952997 785008364 2017347013 16929898
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1316020886386362647) 781495587 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (181476958389696614) 214298896 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (405733901388833234) 1960856444 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (737624147409461094) 412123624 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2848549155911330346) 1113952997 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1615246181111513916) 785008364 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1099238190188574503) 2017347013 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2829698957825285118) 16929898 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_1 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) (word 1655404416 0 0 0 0 0 0 0) = (word 781495587 214298896 1960856444 412123624 1113952997 785008364 2017347013 16929898) := by
  rw [natural_eval_four (n := 1),SecondEncoder19Double4,SecondEncoder19Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1370450267 0 0 0 0 0 0 0)*b) SecondEncoder19N2_1Even SecondEncoder19N2_1Odd) SecondEncoder19N2_1Join
theorem SecondEncoder19N2_5Even : (word 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055) + (word 1655404416 0 0 0 0 0 0 0) * (word 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331) = (word 1057899542 1056862997 1229358628 2030764664 1039119306 829283269 827668208 1277452355) := by
  exact scalar_horner_cells 1655404416 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331 1057899542 1056862997 1229358628 2030764664 1039119306 829283269 827668208 1277452355
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2260959892305948160) 1057899542 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (839625644146986223) 1056862997 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1215946469551813734) 1229358628 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2090525197232041802) 2030764664 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1873161982437365246) 1039119306 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (111445524411186571) 829283269 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2570382154265365769) 827668208 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2877886361820709751) 1277452355 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_5Odd : (word 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285) + (word 1655404416 0 0 0 0 0 0 0) * (word 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097) = (word 1020140972 1909670344 1230456472 2068192522 1903175677 2003389503 1931143180 1990892717) := by
  exact scalar_horner_cells 1655404416 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097 1020140972 1909670344 1230456472 2068192522 1903175677 2003389503 1931143180 1990892717
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2617100667640774474) 1020140972 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1402376837810013485) 1909670344 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1545308523279364804) 1230456472 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2757773227810550979) 2068192522 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (318133591636422236) 1903175677 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (819317869348893114) 2003389503 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1760806270278541338) 1931143180 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3536152574933908637) 1990892717 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_5Join : (word 1057899542 1056862997 1229358628 2030764664 1039119306 829283269 827668208 1277452355) + (word 1370450267 0 0 0 0 0 0 0) * (word 1020140972 1909670344 1230456472 2068192522 1903175677 2003389503 1931143180 1990892717) = (word 1105207002 1668122962 804696713 1600240826 1015815613 778507178 1522230163 403348695) := by
  exact scalar_horner_cells 1370450267 1057899542 1056862997 1229358628 2030764664 1039119306 829283269 827668208 1277452355 1020140972 1909670344 1230456472 2068192522 1903175677 2003389503 1931143180 1990892717 1105207002 1668122962 804696713 1600240826 1015815613 778507178 1522230163 403348695
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1398052468512939066) 1105207002 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2617108233873644845) 1668122962 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1686279401813636652) 804696713 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2834354996013068038) 1600240826 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2608207615731675065) 1015815613 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2745545680120630570) 778507178 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2646535687473897268) 1522230163 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2728419456858457794) 403348695 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_5 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) (word 1655404416 0 0 0 0 0 0 0) = (word 1105207002 1668122962 804696713 1600240826 1015815613 778507178 1522230163 403348695) := by
  rw [natural_eval_four (n := 1),SecondEncoder19Double4,SecondEncoder19Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1370450267 0 0 0 0 0 0 0)*b) SecondEncoder19N2_5Even SecondEncoder19N2_5Odd) SecondEncoder19N2_5Join
theorem SecondEncoder19N2_9Even : (word 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041) + (word 1655404416 0 0 0 0 0 0 0) * (word 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747) = (word 956341280 1073117462 2093213809 794354184 1360975928 1890778292 81068308 1112571511) := by
  exact scalar_horner_cells 1655404416 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747 956341280 1073117462 2093213809 794354184 1360975928 1890778292 81068308 1112571511
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1521884827945727936) 956341280 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (827074115495117321) 1073117462 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3205529407243108459) 2093213809 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1118946694366120410) 794354184 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1789075589818659502) 1360975928 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (949438670821708243) 1890778292 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2158176474965622000) 81068308 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2601919547486813793) 1112571511 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_9Odd : (word 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742) + (word 1655404416 0 0 0 0 0 0 0) * (word 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285) = (word 816180821 1739639598 1864708557 706955746 2008291393 179771088 1765933567 965199678) := by
  exact scalar_horner_cells 1655404416 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285 816180821 1739639598 1864708557 706955746 2008291393 179771088 1765933567 965199678
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3099801001396045096) 816180821 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2823678953000098070) 1739639598 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (549979042126846913) 1864708557 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (431571600889399735) 706955746 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3277554095270636566) 2008291393 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2129219915089842777) 179771088 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3376721539772249420) 1765933567 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2959289142919611302) 965199678 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_9Join : (word 956341280 1073117462 2093213809 794354184 1360975928 1890778292 81068308 1112571511) + (word 1370450267 0 0 0 0 0 0 0) * (word 816180821 1739639598 1864708557 706955746 2008291393 179771088 1765933567 965199678) = (word 48487696 1405258258 1870301994 1100213005 770253421 1193931831 1369067998 1550156435) := by
  exact scalar_horner_cells 1370450267 956341280 1073117462 2093213809 794354184 1360975928 1890778292 81068308 1112571511 816180821 1739639598 1864708557 706955746 2008291393 179771088 1765933567 965199678 48487696 1405258258 1870301994 1100213005 770253421 1193931831 1369067998 1550156435
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1118535225016070487) 48487696 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2384089552635990128) 1405258258 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2555490341911048528) 1870301994 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (968847691657238366) 1100213005 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2752263477111627859) 770253421 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (246367337439258788) 1193931831 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2420124128480480697) 1369067998 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1322758157535985537) 1550156435 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_9 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) (word 1655404416 0 0 0 0 0 0 0) = (word 48487696 1405258258 1870301994 1100213005 770253421 1193931831 1369067998 1550156435) := by
  rw [natural_eval_four (n := 1),SecondEncoder19Double4,SecondEncoder19Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1370450267 0 0 0 0 0 0 0)*b) SecondEncoder19N2_9Even SecondEncoder19N2_9Odd) SecondEncoder19N2_9Join
theorem SecondEncoder19N2_13Even : (word 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509) + (word 1655404416 0 0 0 0 0 0 0) * (word 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963) = (word 659689215 25653692 2102282241 1940540603 1635872461 1714642347 1154443446 1955363856) := by
  exact scalar_horner_cells 1655404416 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963 659689215 25653692 2102282241 1940540603 1635872461 1714642347 1154443446 1955363856
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3241586474433983372) 659689215 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3036757982458018596) 25653692 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2757200049426870869) 2102282241 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3136484139937316177) 1940540603 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3139161821959706806) 1635872461 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1096756370952319348) 1714642347 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (537042823265353090) 1154443446 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2689694414085099117) 1955363856 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_13Odd : (word 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964) + (word 1655404416 0 0 0 0 0 0 0) * (word 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140) = (word 358151699 638745848 89033122 605116457 1457145259 1043076121 489628500 2045422492) := by
  exact scalar_horner_cells 1655404416 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140 358151699 638745848 89033122 605116457 1457145259 1043076121 489628500 2045422492
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (628963371045349470) 358151699 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (936074290423875521) 638745848 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1964103999075040581) 89033122 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1843913329893150042) 605116457 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3389391918466544047) 1457145259 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1962473529512549771) 1043076121 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (395369984923393412) 489628500 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1868327731466299204) 2045422492 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_13Join : (word 659689215 25653692 2102282241 1940540603 1635872461 1714642347 1154443446 1955363856) + (word 1370450267 0 0 0 0 0 0 0) * (word 358151699 638745848 89033122 605116457 1457145259 1043076121 489628500 2045422492) = (word 41672619 489649558 1909301102 923327359 972913557 1642126262 1192902245 80481358) := by
  exact scalar_horner_cells 1370450267 659689215 25653692 2102282241 1940540603 1635872461 1714642347 1154443446 1955363856 358151699 638745848 89033122 605116457 1457145259 1043076121 489628500 2045422492 41672619 489649558 1909301102 923327359 972913557 1642126262 1192902245 80481358
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (490829092180742848) 41672619 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (875369417962395108) 489649558 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (122015467919025815) 1909301102 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (829282012002284622) 923327359 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1996945110890206614) 972913557 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1429483950240416654) 1642126262 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (671011509710252946) 1192902245 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2803149802244569220) 80481358 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_13 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) (word 1655404416 0 0 0 0 0 0 0) = (word 41672619 489649558 1909301102 923327359 972913557 1642126262 1192902245 80481358) := by
  rw [natural_eval_four (n := 1),SecondEncoder19Double4,SecondEncoder19Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1370450267 0 0 0 0 0 0 0)*b) SecondEncoder19N2_13Even SecondEncoder19N2_13Odd) SecondEncoder19N2_13Join
theorem SecondEncoder19N1_1Even : (word 781495587 214298896 1960856444 412123624 1113952997 785008364 2017347013 16929898) + (word 450937833 0 0 0 0 0 0 0) * (word 1105207002 1668122962 804696713 1600240826 1015815613 778507178 1522230163 403348695) = (word 195429083 196229749 844724883 1980648590 1554670292 1897141772 1800553111 256850003) := by
  exact scalar_horner_cells 450937833 781495587 214298896 1960856444 412123624 1113952997 785008364 2017347013 16929898 1105207002 1668122962 804696713 1600240826 1015815613 778507178 1522230163 403348695 195429083 196229749 844724883 1980648590 1554670292 1897141772 1800553111 256850003
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (498379651279802253) 195429083 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (752219753876120242) 196229749 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (362868193943299373) 844724883 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (721609130766693682) 1980648590 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (458069692367739626) 1554670292 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (351058340607273638) 1897141772 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (686431173047803792) 1800553111 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (181885186483607833) 256850003 2147483647).mpr (by norm_num))
theorem SecondEncoder19N1_1Odd : (word 48487696 1405258258 1870301994 1100213005 770253421 1193931831 1369067998 1550156435) + (word 450937833 0 0 0 0 0 0 0) * (word 41672619 489649558 1909301102 923327359 972913557 1642126262 1192902245 80481358) = (word 891762358 803648820 1748437680 411295478 1531866494 1945836237 1867659832 1488846462) := by
  exact scalar_horner_cells 450937833 48487696 1405258258 1870301994 1100213005 770253421 1193931831 1369067998 1550156435 41672619 489649558 1909301102 923327359 972913557 1642126262 1192902245 80481358 891762358 803648820 1748437680 411295478 1531866494 1945836237 1867659832 1488846462
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (18791760555782323) 891762358 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (220801512019186072) 803648820 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (860976103350693960) 1748437680 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (416363239517286052) 411295478 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (438723531860155402) 1531866494 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (740496859292602077) 1945836237 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (537924754710203083) 1867659832 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (36292090723573649) 1488846462 2147483647).mpr (by norm_num))
theorem SecondEncoder19N1_1Join : (word 195429083 196229749 844724883 1980648590 1554670292 1897141772 1800553111 256850003) + (word 245581996 0 0 0 0 0 0 0) * (word 891762358 803648820 1748437680 411295478 1531866494 1945836237 1867659832 1488846462) = (word 425200956 1530982451 743513921 1926036498 1775399212 1360931412 89399424 384409893) := by
  exact scalar_horner_cells 245581996 195429083 196229749 844724883 1980648590 1554670292 1897141772 1800553111 256850003 891762358 803648820 1748437680 411295478 1531866494 1945836237 1867659832 1488846462 425200956 1530982451 743513921 1926036498 1775399212 1360931412 89399424 384409893
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (219000780030735651) 425200956 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (197361681494874469) 1530982451 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (429384816180734163) 743513921 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (101006766413662678) 1926036498 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (376198832756712316) 1775399212 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (477862348868730824) 1360931412 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (458663631192137783) 89399424 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (365633886132348155) 384409893 2147483647).mpr (by norm_num))
theorem SecondEncoder19N1_1 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) (word 450937833 0 0 0 0 0 0 0) = (word 425200956 1530982451 743513921 1926036498 1775399212 1360931412 89399424 384409893) := by
  rw [natural_eval_four (n := 4),SecondEncoder19Double2,SecondEncoder19Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+0) = 1+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder19N2_1]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+1) = 5+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder19N2_5]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+2) = 9+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder19N2_9]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+3) = 13+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder19N2_13]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 245581996 0 0 0 0 0 0 0)*b) SecondEncoder19N1_1Even SecondEncoder19N1_1Odd) SecondEncoder19N1_1Join
theorem SecondEncoder19N2_2Even : (word 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473) + (word 1655404416 0 0 0 0 0 0 0) * (word 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432) = (word 1820801435 1449144594 1415308642 632463883 2090003731 1075167732 1117474321 1614699781) := by
  exact scalar_horner_cells 1655404416 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432 1820801435 1449144594 1415308642 632463883 2090003731 1075167732 1117474321 1614699781
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2005807952842922546) 1820801435 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3322559257394019581) 1449144594 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3295530160595648241) 1415308642 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2936967525397575996) 632463883 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (291236056349381063) 2090003731 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2131268684103954125) 1075167732 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1062158804631697013) 1117474321 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1757513786689223185) 1614699781 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_2Odd : (word 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874) + (word 1655404416 0 0 0 0 0 0 0) * (word 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147) = (word 371773087 251351468 1052960213 1761081343 1277999138 293687625 1532439395 1264874460) := by
  exact scalar_horner_cells 1655404416 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147 371773087 251351468 1052960213 1761081343 1277999138 293687625 1532439395 1264874460
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2863239837395207090) 371773087 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3271053791510730108) 251351468 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (773164285148609585) 1052960213 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3079851585782435481) 1761081343 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1179819302814849363) 1277999138 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1502319662121005501) 293687625 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1062807409532565497) 1532439395 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2133667550228895026) 1264874460 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_2Join : (word 1820801435 1449144594 1415308642 632463883 2090003731 1075167732 1117474321 1614699781) + (word 1370450267 0 0 0 0 0 0 0) * (word 371773087 251351468 1052960213 1761081343 1277999138 293687625 1532439395 1264874460) = (word 631051241 140072660 1032866985 601695499 970523526 947350157 828025619 1610197743) := by
  exact scalar_horner_cells 1370450267 1820801435 1449144594 1415308642 632463883 2090003731 1075167732 1117474321 1614699781 371773087 251351468 1052960213 1761081343 1277999138 293687625 1532439395 1264874460 631051241 140072660 1032866985 601695499 970523526 947350157 828025619 1610197743
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (509496528163365664) 631051241 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (344464687880586550) 140072660 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1443029606461535513) 1032866985 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2413474397355532464) 601695499 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1751434261987873577) 970523526 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (402484285171013607) 947350157 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2100131979156542786) 828025619 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1733447543043180601) 1610197743 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_2 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) (word 1655404416 0 0 0 0 0 0 0) = (word 631051241 140072660 1032866985 601695499 970523526 947350157 828025619 1610197743) := by
  rw [natural_eval_four (n := 1),SecondEncoder19Double4,SecondEncoder19Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1370450267 0 0 0 0 0 0 0)*b) SecondEncoder19N2_2Even SecondEncoder19N2_2Odd) SecondEncoder19N2_2Join
theorem SecondEncoder19N2_6Even : (word 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071) + (word 1655404416 0 0 0 0 0 0 0) * (word 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243) = (word 1099215820 540637442 2088356214 2117095374 915776129 1145786993 654643828 393274263) := by
  exact scalar_horner_cells 1655404416 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243 1099215820 540637442 2088356214 2117095374 915776129 1145786993 654643828 393274263
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2318219610331857636) 1099215820 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (699714592947680148) 540637442 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2893939281781791891) 2088356214 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (170928645172480618) 2117095374 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (177232249356964588) 915776129 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1952734938236735048) 1145786993 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1826343844956085850) 654643828 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1331675586518238159) 393274263 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_6Odd : (word 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363) + (word 1655404416 0 0 0 0 0 0 0) * (word 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641) = (word 1514156788 1264945556 1054264777 1151733679 2095553848 1337155473 1381767881 1023079592) := by
  exact scalar_horner_cells 1655404416 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641 1514156788 1264945556 1054264777 1151733679 2095553848 1337155473 1381767881 1023079592
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3354867848280436195) 1514156788 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2234340625822619560) 1264945556 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1069933189291866279) 1054264777 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (316985108040630050) 1151733679 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2230356402390432399) 2095553848 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3307276339868320499) 1337155473 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3517782069347926650) 1381767881 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2550499200373658019) 1023079592 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_6Join : (word 1099215820 540637442 2088356214 2117095374 915776129 1145786993 654643828 393274263) + (word 1370450267 0 0 0 0 0 0 0) * (word 1514156788 1264945556 1054264777 1151733679 2095553848 1337155473 1381767881 1023079592) = (word 1839280853 587769999 1522363529 1159123835 493107807 322731853 1370828689 1086399341) := by
  exact scalar_horner_cells 1370450267 1099215820 540637442 2088356214 2117095374 915776129 1145786993 654643828 393274263 1514156788 1264945556 1054264777 1151733679 2095553848 1337155473 1381767881 1023079592 1839280853 587769999 1522363529 1159123835 493107807 322731853 1370828689 1086399341
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2075076575493678216) 1839280853 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1733544975501300894) 587769999 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1444817447216701673) 1522363529 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1578393730015537667) 1159123835 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2871852331420253545) 493107807 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1832505076139148284) 322731853 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1893644162103118055) 1370828689 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1402079700411925327) 1086399341 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_6 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) (word 1655404416 0 0 0 0 0 0 0) = (word 1839280853 587769999 1522363529 1159123835 493107807 322731853 1370828689 1086399341) := by
  rw [natural_eval_four (n := 1),SecondEncoder19Double4,SecondEncoder19Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1370450267 0 0 0 0 0 0 0)*b) SecondEncoder19N2_6Even SecondEncoder19N2_6Odd) SecondEncoder19N2_6Join
theorem SecondEncoder19N2_10Even : (word 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547) + (word 1655404416 0 0 0 0 0 0 0) * (word 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058) = (word 2085282655 557308275 752510083 1651157202 329489303 2011170480 1612835987 1066950444) := by
  exact scalar_horner_cells 1655404416 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058 2085282655 557308275 752510083 1651157202 329489303 2011170480 1612835987 1066950444
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1783782144284842638) 2085282655 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3088047825284625197) 557308275 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2677932666422462814) 752510083 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (313484987220834036) 1651157202 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2280678704899582257) 329489303 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2216104386564565067) 2011170480 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (376437010005437861) 1612835987 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2390220323904607675) 1066950444 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_10Odd : (word 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010) + (word 1655404416 0 0 0 0 0 0 0) * (word 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762) = (word 2058878691 1079176837 1560789656 2011104262 1490316850 530589516 319369978 2035486859) := by
  exact scalar_horner_cells 1655404416 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762 2058878691 1079176837 1560789656 2011104262 1490316850 530589516 319369978 2035486859
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1526744507232015055) 2058878691 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2193397292981151766) 1079176837 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2069015165182576111) 1560789656 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1497011745688001414) 2011104262 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3499302382116037694) 1490316850 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2152126006811713765) 530589516 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (165568732497756981) 319369978 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3358805234298737002) 2035486859 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_10Join : (word 2085282655 557308275 752510083 1651157202 329489303 2011170480 1612835987 1066950444) + (word 1370450267 0 0 0 0 0 0 0) * (word 2058878691 1079176837 1560789656 2011104262 1490316850 530589516 319369978 2035486859) = (word 1908094189 1300156670 1186156254 1777398546 657945253 1661917840 1767603698 156899195) := by
  exact scalar_horner_cells 1370450267 2085282655 557308275 752510083 1651157202 329489303 2011170480 1612835987 1066950444 2058878691 1079176837 1560789656 2011104262 1490316850 530589516 319369978 2035486859 1908094189 1300156670 1186156254 1777398546 657945253 1661917840 1767603698 156899195
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2821590853886843152) 1908094189 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1478958184964173754) 1300156670 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2138984601548548235) 1186156254 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2756118374473895156) 1777398546 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2042405125326588253) 657945253 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (727146545880771252) 1661917840 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (437680673234720113) 1767603698 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2789533510458491797) 156899195 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_10 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) (word 1655404416 0 0 0 0 0 0 0) = (word 1908094189 1300156670 1186156254 1777398546 657945253 1661917840 1767603698 156899195) := by
  rw [natural_eval_four (n := 1),SecondEncoder19Double4,SecondEncoder19Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1370450267 0 0 0 0 0 0 0)*b) SecondEncoder19N2_10Even SecondEncoder19N2_10Odd) SecondEncoder19N2_10Join
theorem SecondEncoder19N2_14Even : (word 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597) + (word 1655404416 0 0 0 0 0 0 0) * (word 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208) = (word 1507433862 559158292 1509013737 2094955263 1867845946 1146748651 1056245317 144258584) := by
  exact scalar_horner_cells 1655404416 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208 1507433862 559158292 1509013737 2094955263 1867845946 1146748651 1056245317 144258584
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1662863550067130969) 1507433862 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1692811836368874825) 559158292 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2591752995226138029) 1509013737 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2371597512102069313) 2094955263 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2412264231457056295) 1867845946 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (262423097663118870) 1146748651 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2670569078444621162) 1056245317 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1616943094131336125) 144258584 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_14Odd : (word 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824) + (word 1655404416 0 0 0 0 0 0 0) * (word 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825) = (word 934290995 1192010751 1795437504 930953631 111913439 981464758 1298346665 2083198268) := by
  exact scalar_horner_cells 1655404416 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825 934290995 1192010751 1795437504 930953631 111913439 981464758 1298346665 2083198268
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1415280892123281729) 934290995 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1557843168392609736) 1192010751 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1693546901930169314) 1795437504 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2321519261736883887) 930953631 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1755027518814253417) 111913439 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1590207947913091918) 981464758 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2550292236912445467) 1298346665 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3064279095553430024) 2083198268 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_14Join : (word 1507433862 559158292 1509013737 2094955263 1867845946 1146748651 1056245317 144258584) + (word 1370450267 0 0 0 0 0 0 0) * (word 934290995 1192010751 1795437504 930953631 111913439 981464758 1298346665 2083198268) = (word 1216931198 163468356 37039806 1763604188 1773776942 1841724630 1021914297 652266231) := by
  exact scalar_horner_cells 1370450267 1507433862 559158292 1509013737 2094955263 1867845946 1146748651 1056245317 144258584 934290995 1192010751 1795437504 930953631 111913439 981464758 1298346665 2083198268 1216931198 163468356 37039806 1763604188 1773776942 1841724630 1021914297 652266231
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1280399345060879527) 1216931198 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1633591452533978809) 163468356 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2460557808247627305) 37039806 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1275825654263524740) 1763604188 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (153371804226284159) 1773776942 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1345048640798939037) 1841724630 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1779319534764054872) 1021914297 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2854919622738796140) 652266231 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_14 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) (word 1655404416 0 0 0 0 0 0 0) = (word 1216931198 163468356 37039806 1763604188 1773776942 1841724630 1021914297 652266231) := by
  rw [natural_eval_four (n := 1),SecondEncoder19Double4,SecondEncoder19Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1370450267 0 0 0 0 0 0 0)*b) SecondEncoder19N2_14Even SecondEncoder19N2_14Odd) SecondEncoder19N2_14Join
theorem SecondEncoder19N1_2Even : (word 631051241 140072660 1032866985 601695499 970523526 947350157 828025619 1610197743) + (word 450937833 0 0 0 0 0 0 0) * (word 1839280853 587769999 1522363529 1159123835 493107807 322731853 1370828689 1086399341) = (word 1785845501 236647678 311574726 14435748 299137339 149487566 2089201879 213377137) := by
  exact scalar_horner_cells 450937833 631051241 140072660 1032866985 601695499 970523526 947350157 828025619 1610197743 1839280853 587769999 1522363529 1159123835 493107807 322731853 1370828689 1086399341 1785845501 236647678 311574726 14435748 299137339 149487566 2089201879 213377137
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (829401322761262790) 1785845501 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (265047729791544827) 236647678 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (686491311838359642) 311574726 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (522692790935245054) 14435748 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (222360966894485757) 299137339 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (145532003379244706) 149487566 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (618158519259916556) 2089201879 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (489898566213365796) 213377137 2147483647).mpr (by norm_num))
theorem SecondEncoder19N1_2Odd : (word 1908094189 1300156670 1186156254 1777398546 657945253 1661917840 1767603698 156899195) + (word 450937833 0 0 0 0 0 0 0) * (word 1216931198 163468356 37039806 1763604188 1773776942 1841724630 1021914297 652266231) = (word 1721646031 1265964029 2121023933 969374631 1021261074 203067409 1867542449 1557587304) := by
  exact scalar_horner_cells 450937833 1908094189 1300156670 1186156254 1777398546 657945253 1661917840 1767603698 156899195 1216931198 163468356 37039806 1763604188 1773776942 1841724630 1021914297 652266231 1721646031 1265964029 2121023933 969374631 1021261074 203067409 1867542449 1557587304
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (548760319244308123) 1721646031 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (73714067518869218) 1265964029 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (16702651038536652) 2121023933 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (795275852583843150) 969374631 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (799863131108791939) 1021261074 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (830503315296844630) 203067409 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (460819820368502099) 1867542449 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (294131520903116618) 1557587304 2147483647).mpr (by norm_num))
theorem SecondEncoder19N1_2Join : (word 1785845501 236647678 311574726 14435748 299137339 149487566 2089201879 213377137) + (word 245581996 0 0 0 0 0 0 0) * (word 1721646031 1265964029 2121023933 969374631 1021261074 203067409 1867542449 1557587304) = (word 1344107615 1192991512 899133589 1369102387 203768302 1299966894 1047089052 695546310) := by
  exact scalar_horner_cells 245581996 1785845501 236647678 311574726 14435748 299137339 149487566 2089201879 213377137 1721646031 1265964029 2121023933 969374631 1021261074 203067409 1867542449 1557587304 1344107615 1192991512 899133589 1369102387 203768302 1299966894 1047089052 695546310
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (422805270484303377) 1344107615 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (310897973342669562) 1192991512 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (520885291341484994) 899133589 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (238060956767179224) 1369102387 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (250803333289161043) 203768302 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (49869699774255930) 1299966894 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (458634804329350083) 1047089052 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (382515399273955921) 695546310 2147483647).mpr (by norm_num))
theorem SecondEncoder19N1_2 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) (word 450937833 0 0 0 0 0 0 0) = (word 1344107615 1192991512 899133589 1369102387 203768302 1299966894 1047089052 695546310) := by
  rw [natural_eval_four (n := 4),SecondEncoder19Double2,SecondEncoder19Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+0) = 2+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder19N2_2]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+1) = 6+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder19N2_6]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+2) = 10+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder19N2_10]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+3) = 14+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder19N2_14]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 245581996 0 0 0 0 0 0 0)*b) SecondEncoder19N1_2Even SecondEncoder19N1_2Odd) SecondEncoder19N1_2Join
theorem SecondEncoder19N2_3Even : (word 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197) + (word 1655404416 0 0 0 0 0 0 0) * (word 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545) = (word 410050496 204550943 1951171381 2023042461 2004528691 280968828 1936078071 1231848045) := by
  exact scalar_horner_cells 1655404416 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545 410050496 204550943 1951171381 2023042461 2004528691 280968828 1936078071 1231848045
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1251532327905145781) 410050496 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3126750299204111733) 204550943 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3265409869031301442) 1951171381 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3427642101036372212) 2023042461 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1102628240073165086) 2004528691 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2373091383664798311) 280968828 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1776012803851346047) 1936078071 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1602031769785557917) 1231848045 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_3Odd : (word 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592) + (word 1655404416 0 0 0 0 0 0 0) * (word 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735) = (word 447424974 104881331 154748266 1723834980 861994469 603452586 955130883 1121603210) := by
  exact scalar_horner_cells 1655404416 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735 447424974 104881331 154748266 1723834980 861994469 603452586 955130883 1121603210
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2041827484227279679) 447424974 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1275191704694789248) 104881331 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (490630946125193452) 154748266 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (216380789003003912) 1723834980 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2691857584006771065) 861994469 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (296850723872355416) 603452586 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1666539809590258114) 955130883 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3009615838955287352) 1121603210 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_3Join : (word 410050496 204550943 1951171381 2023042461 2004528691 280968828 1936078071 1231848045) + (word 1370450267 0 0 0 0 0 0 0) * (word 447424974 104881331 154748266 1723834980 861994469 603452586 955130883 1121603210) = (word 440735333 812768653 1014598581 3997312 678208811 778511449 305394756 473746093) := by
  exact scalar_horner_cells 1370450267 410050496 204550943 1951171381 2023042461 2004528691 280968828 1936078071 1231848045 447424974 104881331 154748266 1723834980 861994469 603452586 955130883 1121603210 440735333 812768653 1014598581 3997312 678208811 778511449 305394756 473746093
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (613173675490818554) 440735333 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (143734648276816320) 812768653 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (212074804408658403) 1014598581 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2362430110627982121) 3997312 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1181320552198101914) 678208811 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (827001757886509290) 778511449 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1308959375563373832) 305394756 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1537101419844405115) 473746093 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_3 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) (word 1655404416 0 0 0 0 0 0 0) = (word 440735333 812768653 1014598581 3997312 678208811 778511449 305394756 473746093) := by
  rw [natural_eval_four (n := 1),SecondEncoder19Double4,SecondEncoder19Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1370450267 0 0 0 0 0 0 0)*b) SecondEncoder19N2_3Even SecondEncoder19N2_3Odd) SecondEncoder19N2_3Join
theorem SecondEncoder19N2_7Even : (word 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856) + (word 1655404416 0 0 0 0 0 0 0) * (word 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086) = (word 1726514085 359019202 1591728156 782273375 2036432177 1904725181 1508978260 672151627) := by
  exact scalar_horner_cells 1655404416 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086 1726514085 359019202 1591728156 782273375 2036432177 1904725181 1508978260 672151627
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2239916975595516519) 1726514085 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1211513647969722437) 359019202 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (111178187081900075) 1591728156 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2681524869722745356) 782273375 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (391121106322745356) 2036432177 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2091668388550646299) 1904725181 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1378793966566916791) 1508978260 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1273560700022097632) 672151627 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_7Odd : (word 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752) + (word 1655404416 0 0 0 0 0 0 0) * (word 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067) = (word 440888536 1764035265 87988407 340750040 1877495110 704918990 1557667785 93988348) := by
  exact scalar_horner_cells 1655404416 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067 440888536 1764035265 87988407 340750040 1877495110 704918990 1557667785 93988348
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1494969704065337035) 440888536 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2374148127490815096) 1764035265 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3337905723930139026) 87988407 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (944456711221586456) 340750040 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1554867690898738540) 1877495110 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1223700308774702057) 704918990 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1529296531199742362) 1557667785 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1508775427260917624) 93988348 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_7Join : (word 1726514085 359019202 1591728156 782273375 2036432177 1904725181 1508978260 672151627) + (word 1370450267 0 0 0 0 0 0 0) * (word 440888536 1764035265 87988407 340750040 1877495110 704918990 1557667785 93988348) = (word 1516110486 1426241115 942996659 636593053 1223362480 733653339 242543564 373771845) := by
  exact scalar_horner_cells 1370450267 1726514085 359019202 1591728156 782273375 2036432177 1904725181 1508978260 672151627 440888536 1764035265 87988407 340750040 1877495110 704918990 1557667785 93988348 1516110486 1426241115 942996659 636593053 1223362480 733653339 242543564 373771845
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (604215813604953197) 1516110486 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2417522600275684957) 1426241115 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (120583737457782825) 942996659 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (466980984080534055) 636593053 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2573013676827126547) 1223362480 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (966056419963595511) 733653339 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2134706233359526855) 242543564 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (128806357283640543) 373771845 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_7 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) (word 1655404416 0 0 0 0 0 0 0) = (word 1516110486 1426241115 942996659 636593053 1223362480 733653339 242543564 373771845) := by
  rw [natural_eval_four (n := 1),SecondEncoder19Double4,SecondEncoder19Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1370450267 0 0 0 0 0 0 0)*b) SecondEncoder19N2_7Even SecondEncoder19N2_7Odd) SecondEncoder19N2_7Join
theorem SecondEncoder19N2_11Even : (word 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563) + (word 1655404416 0 0 0 0 0 0 0) * (word 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138) = (word 1179280911 445297290 1701444480 1464805128 199605598 1732246001 765655479 463623929) := by
  exact scalar_horner_cells 1655404416 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138 1179280911 445297290 1701444480 1464805128 199605598 1732246001 765655479 463623929
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2218179829893253236) 1179280911 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1777629273431204282) 445297290 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (862145109649265327) 1701444480 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3163379510271933753) 1464805128 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (991338823862573709) 199605598 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2059487559948857317) 1732246001 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3343983887160347253) 765655479 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3372153383338753971) 463623929 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_11Odd : (word 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091) + (word 1655404416 0 0 0 0 0 0 0) * (word 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183) = (word 200628997 1130548838 541608044 896597453 2124954398 1208301765 176846529 1213669519) := by
  exact scalar_horner_cells 1655404416 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183 200628997 1130548838 541608044 896597453 2124954398 1208301765 176846529 1213669519
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2305252196934585779) 200628997 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (766349136350777713) 1130548838 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (600809742505035230) 541608044 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2792395245758698608) 896597453 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (132103004131005736) 2124954398 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2999928486623277732) 1208301765 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (724846524985253531) 176846529 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (217540309403134219) 1213669519 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_11Join : (word 1179280911 445297290 1701444480 1464805128 199605598 1732246001 765655479 463623929) + (word 1370450267 0 0 0 0 0 0 0) * (word 200628997 1130548838 541608044 896597453 2124954398 1208301765 176846529 1213669519) = (word 2112058553 504153590 1195245854 751841531 1246238386 1996813648 2100914803 1038145042) := by
  exact scalar_horner_cells 1370450267 1179280911 445297290 1701444480 1464805128 199605598 1732246001 765655479 463623929 200628997 1130548838 541608044 896597453 2124954398 1208301765 176846529 1213669519 2112058553 504153590 1195245854 751841531 1246238386 1996813648 2100914803 1038145042
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (274952063685873110) 2112058553 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1549360957338937036) 504153590 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (742246890210592228) 1195245854 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1228742220320175079) 751841531 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2912144322301529864) 1246238386 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1655917478193067256) 1996813648 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (242359373651728722) 2100914803 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1663273716826935502) 1038145042 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_11 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) (word 1655404416 0 0 0 0 0 0 0) = (word 2112058553 504153590 1195245854 751841531 1246238386 1996813648 2100914803 1038145042) := by
  rw [natural_eval_four (n := 1),SecondEncoder19Double4,SecondEncoder19Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1370450267 0 0 0 0 0 0 0)*b) SecondEncoder19N2_11Even SecondEncoder19N2_11Odd) SecondEncoder19N2_11Join
theorem SecondEncoder19N2_15Even : (word 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518) + (word 1655404416 0 0 0 0 0 0 0) * (word 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376) = (word 585797160 406291607 360002143 302785914 1678853520 818075762 851465001 308419279) := by
  exact scalar_horner_cells 1655404416 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376 585797160 406291607 360002143 302785914 1678853520 818075762 851465001 308419279
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2935847135887629139) 585797160 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3064407186981099619) 406291607 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2689883556406914223) 360002143 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1505885270963138592) 302785914 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3446220793471198837) 1678853520 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1737960494167614649) 818075762 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2424387059095831754) 851465001 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (156179753593495934) 308419279 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_15Odd : (word 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715) + (word 1655404416 0 0 0 0 0 0 0) * (word 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641) = (word 887900912 1254070422 1162832363 1706658404 804854890 1434098676 1630089926 1615180915) := by
  exact scalar_horner_cells 1655404416 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641 887900912 1254070422 1162832363 1706658404 804854890 1434098676 1630089926 1615180915
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (53350793976297065) 887900912 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3397521971375947807) 1254070422 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2604175977324454249) 1162832363 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3170942219921564696) 1706658404 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (526276819525939317) 804854890 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (363150846330291306) 1434098676 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1945548876470107644) 1630089926 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1899913676430377371) 1615180915 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_15Join : (word 585797160 406291607 360002143 302785914 1678853520 818075762 851465001 308419279) + (word 1370450267 0 0 0 0 0 0 0) * (word 887900912 1254070422 1162832363 1706658404 804854890 1434098676 1630089926 1615180915) = (word 695971714 874903025 973174926 1409952767 861485899 1671960283 999542265 1564046699) := by
  exact scalar_horner_cells 1370450267 585797160 406291607 360002143 302785914 1678853520 818075762 851465001 308419279 887900912 1254070422 1162832363 1706658404 804854890 1434098676 1630089926 1615180915 695971714 874903025 973174926 1409952767 861485899 1671960283 999542265 1564046699
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1216824042505740664) 695971714 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1718641145072994281) 874903025 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1593603922709593064) 973174926 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2338890465742379782) 1409952767 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1103013600575609150) 861485899 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1965360914246622254) 1671960283 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2233957175172175243) 999542265 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2213525116523473584) 1564046699 2147483647).mpr (by norm_num))
theorem SecondEncoder19N2_15 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) (word 1655404416 0 0 0 0 0 0 0) = (word 695971714 874903025 973174926 1409952767 861485899 1671960283 999542265 1564046699) := by
  rw [natural_eval_four (n := 1),SecondEncoder19Double4,SecondEncoder19Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1370450267 0 0 0 0 0 0 0)*b) SecondEncoder19N2_15Even SecondEncoder19N2_15Odd) SecondEncoder19N2_15Join
theorem SecondEncoder19N1_3Even : (word 440735333 812768653 1014598581 3997312 678208811 778511449 305394756 473746093) + (word 450937833 0 0 0 0 0 0 0) * (word 1516110486 1426241115 942996659 636593053 1223362480 733653339 242543564 373771845) = (word 134707782 4913991 396188086 1008940434 914455763 555371817 1472468882 919548226) := by
  exact scalar_horner_cells 450937833 440735333 812768653 1014598581 3997312 678208811 778511449 305394756 473746093 1516110486 1426241115 942996659 636593053 1223362480 733653339 242543564 373771845 134707782 4913991 396188086 1008940434 914455763 555371817 1472468882 919548226
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (683671577586152171) 134707782 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (643146078546372448) 4913991 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (425232870950298528) 396188086 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (287063891826671461) 1008940434 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (551660426382914651) 914455763 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (330832047640385836) 555371817 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (109372069463651568) 1472468882 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (168547866294457978) 919548226 2147483647).mpr (by norm_num))
theorem SecondEncoder19N1_3Odd : (word 2112058553 504153590 1195245854 751841531 1246238386 1996813648 2100914803 1038145042) + (word 450937833 0 0 0 0 0 0 0) * (word 695971714 874903025 973174926 1409952767 861485899 1671960283 999542265 1564046699) = (word 1151086499 918780291 634850356 1616583791 152140224 116897528 1560752323 181441676) := by
  exact scalar_horner_cells 450937833 2112058553 504153590 1195245854 751841531 1246238386 1996813648 2100914803 1038145042 695971714 874903025 973174926 1409952767 861485899 1671960283 999542265 1564046699 1151086499 918780291 634850356 1616583791 152140224 116897528 1560752323 181441676
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (313839978652514315) 1151086499 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (394526874682798415) 918780291 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (438841393455621212) 634850356 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (635801046135175442) 1616583791 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (388476585701355253) 152140224 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (753950148874900387) 116897528 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (450731425071926548) 1560752323 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (705287830196008309) 181441676 2147483647).mpr (by norm_num))
theorem SecondEncoder19N1_3Join : (word 134707782 4913991 396188086 1008940434 914455763 555371817 1472468882 919548226) + (word 245581996 0 0 0 0 0 0 0) * (word 1151086499 918780291 634850356 1616583791 152140224 116897528 1560752323 181441676) = (word 1425993432 1417262233 553121617 1359702525 1053213835 196278068 521938917 1662712658) := by
  exact scalar_horner_cells 245581996 134707782 4913991 396188086 1008940434 914455763 555371817 1472468882 919548226 1151086499 918780291 634850356 1616583791 152140224 116897528 1560752323 181441676 1425993432 1417262233 553121617 1359702525 1053213835 196278068 521938917 1662712658
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (282686120127779786) 1425993432 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (225635897754154827) 1417262233 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (155907817983978662) 553121617 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (397003875103967270) 1359702525 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (37362900796262867) 1053213835 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (28707928809077705) 196278068 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (383292672216445590) 521938917 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (44558809869213522) 1662712658 2147483647).mpr (by norm_num))
theorem SecondEncoder19N1_3 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) (word 450937833 0 0 0 0 0 0 0) = (word 1425993432 1417262233 553121617 1359702525 1053213835 196278068 521938917 1662712658) := by
  rw [natural_eval_four (n := 4),SecondEncoder19Double2,SecondEncoder19Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+0) = 3+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder19N2_3]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+1) = 7+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder19N2_7]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+2) = 11+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder19N2_11]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+3) = 15+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder19N2_15]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 245581996 0 0 0 0 0 0 0)*b) SecondEncoder19N1_3Even SecondEncoder19N1_3Odd) SecondEncoder19N1_3Join
theorem SecondEncoder19N0_0Even : (word 1399484398 1014614059 184688295 463780773 392726205 226660478 741805055 481521379) + (word 1190461818 0 0 0 0 0 0 0) * (word 425200956 1530982451 743513921 1926036498 1775399212 1360931412 89399424 384409893) = (word 1608950935 2143396398 1116763521 120505793 1776895390 2070467672 669203931 1422393111) := by
  exact scalar_horner_cells 1190461818 1399484398 1014614059 184688295 463780773 392726205 226660478 741805055 481521379 425200956 1530982451 743513921 1926036498 1775399212 1360931412 89399424 384409893 1608950935 2143396398 1116763521 120505793 1776895390 2070467672 669203931 1422393111
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (506185504494582406) 1608950935 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1822576152958169977) 2143396398 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (885124934286656673) 1116763521 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2292872911407214137) 120505793 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2113544973986013621) 1776895390 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1620136883129487494) 2070467672 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (106426601564997887) 669203931 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (457625300559486853) 1422393111 2147483647).mpr (by norm_num))
theorem SecondEncoder19N0_0Odd : (word 1344107615 1192991512 899133589 1369102387 203768302 1299966894 1047089052 695546310) + (word 1190461818 0 0 0 0 0 0 0) * (word 1425993432 1417262233 553121617 1359702525 1053213835 196278068 521938917 1662712658) = (word 610286302 1578206643 1283888240 1183037060 2071417813 1727869526 191113680 666287381) := by
  exact scalar_horner_cells 1190461818 1344107615 1192991512 899133589 1369102387 203768302 1299966894 1047089052 695546310 1425993432 1417262233 553121617 1359702525 1053213835 196278068 521938917 1662712658 610286302 1578206643 1283888240 1183037060 2071417813 1727869526 191113680 666287381
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1697590734858886991) 610286302 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1687196575672911106) 1578206643 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (658470166648053295) 1283888240 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1618673941219792837) 1183037060 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1253810856960620332) 2071417813 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (233661546964774518) 1727869526 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (621348353063860158) 191113680 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1979395934349838554) 666287381 2147483647).mpr (by norm_num))
theorem SecondEncoder19N0_0Join : (word 1608950935 2143396398 1116763521 120505793 1776895390 2070467672 669203931 1422393111) + (word 1706555761 0 0 0 0 0 0 0) * (word 610286302 1578206643 1283888240 1183037060 2071417813 1727869526 191113680 666287381) = (word 1329382784 222218512 2033785243 138281411 1384124671 1920172728 411200272 753739830) := by
  exact scalar_horner_cells 1706555761 1608950935 2143396398 1116763521 120505793 1776895390 2070467672 669203931 1422393111 610286302 1578206643 1283888240 1183037060 2071417813 1727869526 191113680 666287381 1329382784 222218512 2033785243 138281411 1384124671 1920172728 411200272 753739830
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1041487606146436757) 1329382784 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2693297640803516721) 222218512 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2191026873568914161) 2033785243 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2018918710340008453) 138281411 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3534990003990066083) 1384124671 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2948705695922106958) 1920172728 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (326146152279114411) 411200272 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1137056569949545052) 753739830 2147483647).mpr (by norm_num))
theorem SecondEncoder19N0_0 : naturalEval (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) (word 1190461818 0 0 0 0 0 0 0) = (word 1329382784 222218512 2033785243 138281411 1384124671 1920172728 411200272 753739830) := by
  rw [natural_eval_four (n := 16),SecondEncoder19Double0,SecondEncoder19Twice0]
  have hl0 : laneCoefficients 16 0 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+0) = 0+4*j.val
    omega
  rw [hl0]
  rw [SecondEncoder19N1_0]
  have hl1 : laneCoefficients 16 1 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+1) = 1+4*j.val
    omega
  rw [hl1]
  rw [SecondEncoder19N1_1]
  have hl2 : laneCoefficients 16 2 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+2) = 2+4*j.val
    omega
  rw [hl2]
  rw [SecondEncoder19N1_2]
  have hl3 : laneCoefficients 16 3 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+3) = 3+4*j.val
    omega
  rw [hl3]
  rw [SecondEncoder19N1_3]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1706555761 0 0 0 0 0 0 0)*b) SecondEncoder19N0_0Even SecondEncoder19N0_0Odd) SecondEncoder19N0_0Join
theorem SecondEncoder19Actual : ConcreteProjection.secondEncoder FinalMessageValues
    (parentIndex (pinnedQueries ⟨19,by omega⟩)) = Second19Value := by
  unfold ConcreteProjection.secondEncoder
  change naturalEval FinalMessageValues (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine16X ⟨41259,by omega⟩)) = _
  rw [SecondEncoder19X]
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1190461818:ZMod AspisCircleGroupOrder.P) = (word 1190461818 0 0 0 0 0 0 0) from embedded_scalar_word 1190461818,Second19Value]
  simpa only [Nat.one_mul,Nat.zero_add] using SecondEncoder19N0_0
#print axioms SecondEncoder19X
#print axioms SecondEncoder19Actual
end AspisRefine.PinnedArithmetic
