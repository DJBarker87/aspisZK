import AspisPinnedFirstGeometry08
import AspisPinnedFirstGeometryCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
open AspisCircleGroupOrder
theorem CirclePower99 : (g^(99:Nat)).val = (1303248187,75374765) := by
  exact circle_power_odd 98 1757883680 2146872443 1303248187 75374765 CirclePower98 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2722259636681126229) 1303248187 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2229017293992493526) 75374765 2147483647).mpr (by norm_num))
theorem CirclePower198 : (g^(198:Nat)).val = (1388304776,536803269) := by
  exact circle_power_even 99 1303248187 75374765 1388304776 536803269 CirclePower99 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1692774481719981744) 1388304776 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (196464051663602110) 536803269 2147483647).mpr (by norm_num))
theorem CirclePower199 : (g^(199:Nat)).val = (328392223,1882866834) := by
  exact circle_power_odd 198 1388304776 536803269 328392223 1882866834 CirclePower198 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-680672888940439835) 328392223 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1760386870968973186) 1882866834 2147483647).mpr (by norm_num))
theorem CirclePower398 : (g^(398:Nat)).val = (1915229291,1105504804) := by
  exact circle_power_even 199 328392223 1882866834 1915229291 1105504804 CirclePower199 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3437346062450301827) 1915229291 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1236637650460463964) 1105504804 2147483647).mpr (by norm_num))
theorem CirclePower796 : (g^(796:Nat)).val = (700492617,8678681) := by
  exact circle_power_even 398 1915229291 1105504804 700492617 8678681 CirclePower398 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2445962365437284265) 700492617 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4234590363924027928) 8678681 2147483647).mpr (by norm_num))
theorem CirclePower797 : (g^(797:Nat)).val = (1712325274,617364958) := by
  exact circle_power_odd 796 700492617 8678681 1712325274 617364958 CirclePower796 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-11004668715060229) 1712325274 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (888232920297568153) 617364958 2147483647).mpr (by norm_num))
theorem CirclePower1594 : (g^(1594:Nat)).val = (961582484,1428201024) := by
  exact circle_power_even 797 1712325274 617364958 961582484 1428201024 CirclePower797 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2550918352612833312) 961582484 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2114259241730696984) 1428201024 2147483647).mpr (by norm_num))
theorem CirclePower3188 : (g^(3188:Nat)).val = (723462918,438941356) := by
  exact circle_power_even 1594 961582484 1428201024 723462918 438941356 CirclePower1594 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1115117291419038320) 723462918 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2746666176618527232) 438941356 2147483647).mpr (by norm_num))
theorem CirclePower3189 : (g^(3189:Nat)).val = (1937327667,1961722039) := by
  exact circle_power_odd 3188 723462918 438941356 1937327667 1961722039 CirclePower3188 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-556582827564726152) 1937327667 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (917359534403962226) 1961722039 2147483647).mpr (by norm_num))
theorem CirclePower6378 : (g^(6378:Nat)).val = (1397003879,1660662140) := by
  exact circle_power_even 3189 1937327667 1961722039 1397003879 1660662140 CirclePower3189 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-95114868974654632) 1397003879 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7600996762236706026) 1660662140 2147483647).mpr (by norm_num))
theorem CirclePower6379 : (g^(6379:Nat)).val = (900085171,503911022) := by
  exact circle_power_odd 6378 1397003879 1660662140 900085171 503911022 CirclePower6378 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2105739224734473462) 900085171 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1771417438670185697) 503911022 2147483647).mpr (by norm_num))
theorem CirclePower12758 : (g^(12758:Nat)).val = (1204301544,1311167954) := by
  exact circle_power_even 6379 900085171 503911022 1204301544 1311167954 CirclePower6379 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (556226996961014757) 1204301544 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (907125676811309524) 1311167954 2147483647).mpr (by norm_num))
theorem CirclePower25516 : (g^(25516:Nat)).val = (1454571191,117607545) := by
  exact circle_power_even 12758 1204301544 1311167954 1454571191 117607545 CirclePower12758 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-268819194715762180) 1454571191 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3158083182891041952) 117607545 2147483647).mpr (by norm_num))
theorem CirclePower25517 : (g^(25517:Nat)).val = (1665882728,326404633) := by
  exact circle_power_odd 25516 1454571191 117607545 1665882728 326404633 CirclePower25516 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-149127754624862153) 1665882728 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1844413467818406283) 326404633 2147483647).mpr (by norm_num))
theorem CirclePower51034 : (g^(51034:Nat)).val = (734530794,513734140) := by
  exact circle_power_even 25517 1665882728 326404633 734530794 513734140 CirclePower25517 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2668625279004857295) 734530794 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1087503680907757648) 513734140 2147483647).mpr (by norm_num))
theorem CirclePower51035 : (g^(51035:Nat)).val = (316382396,1112153154) := by
  exact circle_power_odd 51034 734530794 513734140 316382396 1112153154 CirclePower51034 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-651420961929675632) 316382396 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (931393732177045742) 1112153154 2147483647).mpr (by norm_num))
theorem CirclePower102070 : (g^(102070:Nat)).val = (2026491358,1673412818) := by
  exact circle_power_even 51035 316382396 1112153154 2026491358 1673412818 CirclePower51035 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1136786817453446900) 2026491358 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (703731359162953968) 1673412818 2147483647).mpr (by norm_num))
theorem CirclePower102071 : (g^(102071:Nat)).val = (945066087,938638813) := by
  exact circle_power_odd 102070 2026491358 1673412818 945066087 938638813 CirclePower102070 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2121907233930764498) 945066087 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2569615004498151270) 938638813 2147483647).mpr (by norm_num))
theorem CirclePower204142 : (g^(204142:Nat)).val = (2074902353,1291846264) := by
  exact circle_power_even 102071 945066087 938638813 2074902353 1291846264 CirclePower102071 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (12107087527442600) 2074902353 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1774151420216469462) 1291846264 2147483647).mpr (by norm_num))
theorem CirclePower204143 : (g^(204143:Nat)).val = (280258332,1523386940) := by
  exact circle_power_odd 204142 2074902353 1291846264 280258332 1523386940 CirclePower204142 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1638076332100574566) 280258332 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2631000717758212047) 1523386940 2147483647).mpr (by norm_num))
theorem CirclePower408286 : (g^(408286:Nat)).val = (1445676593,1462352549) := by
  exact circle_power_even 204143 280258332 1523386940 1445676593 1462352549 CirclePower204143 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2242163036307141376) 1445676593 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (853883765589968160) 1462352549 2147483647).mpr (by norm_num))
theorem CirclePower816572 : (g^(816572:Nat)).val = (460199080,886354330) := by
  exact circle_power_even 408286 1445676593 1462352549 460199080 886354330 CirclePower408286 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-48494166018709752) 460199080 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4228177701606371114) 886354330 2147483647).mpr (by norm_num))
theorem CirclePower816573 : (g^(816573:Nat)).val = (604030903,1558441794) := by
  exact circle_power_odd 816572 460199080 886354330 604030903 1558441794 CirclePower816572 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1123907768886845430) 604030903 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (583537876146431500) 1558441794 2147483647).mpr (by norm_num))
theorem CirclePower1633146 : (g^(1633146:Nat)).val = (1004333649,1880753359) := by
  exact circle_power_even 816573 604030903 1558441794 1004333649 1880753359 CirclePower816573 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2063887493506943027) 1004333649 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1882694008205519964) 1880753359 2147483647).mpr (by norm_num))
theorem CirclePower3266292 : (g^(3266292:Nat)).val = (123643349,400844619) := by
  exact circle_power_even 1633146 1004333649 1880753359 123643349 400844619 CirclePower1633146 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2528547118876127680) 123643349 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3777807767826953982) 400844619 2147483647).mpr (by norm_num))
theorem CirclePower6532584 : (g^(6532584:Nat)).val = (881444528,655286650) := by
  exact circle_power_even 3266292 123643349 400844619 881444528 655286650 CirclePower3266292 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-145388730829319360) 881444528 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (99123542243578062) 655286650 2147483647).mpr (by norm_num))
theorem CirclePower13065168 : (g^(13065168:Nat)).val = (810188150,1038281743) := by
  exact circle_power_even 6532584 881444528 655286650 810188150 1038281743 CirclePower6532584 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (347543862272920284) 810188150 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1155197663827902400) 1038281743 2147483647).mpr (by norm_num))
theorem CirclePower26130336 : (g^(26130336:Nat)).val = (802748331,1863744657) := by
  exact circle_power_even 13065168 810188150 1038281743 802748331 1863744657 CirclePower13065168 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-421624139446695549) 802748331 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1682407129079890900) 1863744657 2147483647).mpr (by norm_num))
theorem CirclePower52260672 : (g^(52260672:Nat)).val = (2015126463,304567545) := by
  exact circle_power_even 26130336 802748331 1863744657 2015126463 304567545 CirclePower26130336 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2829139263572762088) 2015126463 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2992235825633834934) 304567545 2147483647).mpr (by norm_num))
theorem CirclePower104521344 : (g^(104521344:Nat)).val = (1924469670,720580193) := by
  exact circle_power_even 52260672 2015126463 304567545 1924469670 720580193 CirclePower52260672 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3967973272415563344) 1924469670 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1227484239400886670) 720580193 2147483647).mpr (by norm_num))
theorem CirclePower209042688 : (g^(209042688:Nat)).val = (303248795,308755288) := by
  exact circle_power_even 104521344 1924469670 720580193 303248795 308755288 CirclePower104521344 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3184347696205991651) 303248795 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2773469452462492620) 308755288 2147483647).mpr (by norm_num))
theorem CirclePower418085376 : (g^(418085376:Nat)).val = (496102300,1003936592) := by
  exact circle_power_even 209042688 303248795 308755288 496102300 1003936592 CirclePower209042688 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3369996199010919) 496102300 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (187259338071755920) 1003936592 2147483647).mpr (by norm_num))
theorem CirclePower836170752 : (g^(836170752:Nat)).val = (1019811927,281408500) := by
  exact circle_power_even 418085376 496102300 1003936592 1019811927 281408500 CirclePower418085376 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-761771188691284464) 1019811927 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (996110504690723200) 281408500 2147483647).mpr (by norm_num))
theorem FirstGeometry09X : AspisWide.FinalEncoder.exactCircleX (K := WideExact) ⟨252643,by omega⟩ = (word 1019811927 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleX
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(836170752:Int)).val.1) = _
  rw [congrArg Prod.fst (first_circle_coordinates 836170752 1019811927 281408500 CirclePower836170752)]
  rfl
#print axioms FirstGeometry09X
theorem FirstGeometry09Y : AspisWide.FinalEncoder.exactCircleY (K := WideExact) ⟨252643,by omega⟩ = (word 281408500 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleY
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(836170752:Int)).val.2) = _
  rw [congrArg Prod.snd (first_circle_coordinates 836170752 1019811927 281408500 CirclePower836170752)]
  rfl
#print axioms FirstGeometry09Y
end AspisRefine.PinnedArithmetic
