import AspisPinnedFirstGeometry15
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
theorem CirclePower25 : (g^(25:Nat)).val = (1639521757,1306493026) := by
  exact circle_power_odd 24 582862331 1771841829 1639521757 1306493026 CirclePower24 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2246716386492219605) 1639521757 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (739076330433023071) 1306493026 2147483647).mpr (by norm_num))
theorem CirclePower50 : (g^(50:Nat)).val = (1661131656,1602607662) := by
  exact circle_power_even 25 1639521757 1306493026 1661131656 1602607662 CirclePower25 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (981107564689730373) 1661131656 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4284047482991533364) 1602607662 2147483647).mpr (by norm_num))
theorem CirclePower100 : (g^(100:Nat)).val = (1307625421,302110264) := by
  exact circle_power_even 50 1661131656 1602607662 1307625421 302110264 CirclePower50 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (191007060264196092) 1307625421 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5324284638992696544) 302110264 2147483647).mpr (by norm_num))
theorem CirclePower200 : (g^(200:Nat)).val = (2072747763,552213126) := by
  exact circle_power_even 100 1307625421 302110264 2072747763 552213126 CirclePower100 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1618613630031277545) 2072747763 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (790094122302842288) 552213126 2147483647).mpr (by norm_num))
theorem CirclePower201 : (g^(201:Nat)).val = (1520147888,325985670) := by
  exact circle_power_odd 200 2072747763 552213126 1520147888 325985670 CirclePower200 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-700212768438293172) 1520147888 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2628268670685228201) 325985670 2147483647).mpr (by norm_num))
theorem CirclePower402 : (g^(402:Nat)).val = (684316640,356521895) := by
  exact circle_power_even 201 1520147888 325985670 684316640 356521895 CirclePower201 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2204582944345511644) 684316640 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (991092855537529920) 356521895 2147483647).mpr (by norm_num))
theorem CirclePower403 : (g^(403:Nat)).val = (2097939792,505543119) := by
  exact circle_power_odd 402 684316640 356521895 2097939792 505543119 CirclePower402 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-452073976649731305) 2097939792 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (867721590908678510) 505543119 2147483647).mpr (by norm_num))
theorem CirclePower806 : (g^(806:Nat)).val = (864774403,1967537191) := by
  exact circle_power_even 403 2097939792 505543119 864774403 1967537191 CirclePower403 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4145777525688755103) 864774403 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2121198051843782496) 1967537191 2147483647).mpr (by norm_num))
theorem CirclePower1612 : (g^(1612:Nat)).val = (1982745370,399168465) := by
  exact circle_power_even 806 864774403 1967537191 1982745370 399168465 CirclePower806 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3123367829884164072) 1982745370 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3402951599454643946) 399168465 2147483647).mpr (by norm_num))
theorem CirclePower3224 : (g^(3224:Nat)).val = (1895519156,609921201) := by
  exact circle_power_even 1612 1982745370 399168465 1895519156 609921201 CirclePower1612 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3771943738805980675) 1895519156 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1582898851657514100) 609921201 2147483647).mpr (by norm_num))
theorem CirclePower3225 : (g^(3225:Nat)).val = (1507134623,1707293311) := by
  exact circle_power_odd 3224 1895519156 609921201 1507134623 1707293311 CirclePower3224 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-773387290175321111) 1507134623 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2403540701750823790) 1707293311 2147483647).mpr (by norm_num))
theorem CirclePower6450 : (g^(6450:Nat)).val = (478275028,1781190891) := by
  exact circle_power_even 3225 1507134623 1707293311 478275028 1781190891 CirclePower3225 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-643395677939990592) 478275028 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5146241721248813506) 1781190891 2147483647).mpr (by norm_num))
theorem CirclePower6451 : (g^(6451:Nat)).val = (2044666520,957855014) := by
  exact circle_power_odd 6450 478275028 1781190891 2044666520 957855014 CirclePower6450 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2258571107851354237) 2044666520 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (606458393712037826) 957855014 2147483647).mpr (by norm_num))
theorem CirclePower12902 : (g^(12902:Nat)).val = (1527527748,154211604) := by
  exact circle_power_even 6451 2044666520 957855014 1527527748 154211604 CirclePower6451 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3263174950163970204) 1527527748 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3916988156279862560) 154211604 2147483647).mpr (by norm_num))
theorem CirclePower25804 : (g^(25804:Nat)).val = (132479311,2087298565) := by
  exact circle_power_even 12902 1527527748 154211604 132479311 2087298565 CirclePower12902 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2309559802101698688) 132479311 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (471125008347175584) 2087298565 2147483647).mpr (by norm_num))
theorem CirclePower25805 : (g^(25805:Nat)).val = (1010288233,496945687) := by
  exact circle_power_odd 25804 132479311 2087298565 1010288233 496945687 CirclePower25804 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2646719258285975373) 1010288233 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (167985336825491083) 496945687 2147483647).mpr (by norm_num))
theorem CirclePower51610 : (g^(51610:Nat)).val = (1584526017,647891101) := by
  exact circle_power_even 25805 1010288233 496945687 1584526017 647891101 CirclePower25805 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (773727297910360320) 1584526017 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1004116760032402142) 647891101 2147483647).mpr (by norm_num))
theorem CirclePower51611 : (g^(51611:Nat)).val = (1485050065,808741640) := by
  exact circle_power_odd 51610 1584526017 647891101 1485050065 808741640 CirclePower51610 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-821533572915435089) 1485050065 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2009197724702881193) 808741640 2147483647).mpr (by norm_num))
theorem CirclePower103222 : (g^(103222:Nat)).val = (196203526,1709395714) := by
  exact circle_power_even 51611 1485050065 808741640 196203526 1709395714 CirclePower51611 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1551310655286614625) 196203526 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2402043650100413200) 1709395714 2147483647).mpr (by norm_num))
theorem CirclePower103223 : (g^(103223:Nat)).val = (817446744,1971993745) := by
  exact circle_power_odd 103222 196203526 1709395714 817446744 1971993745 CirclePower103222 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2167533975145119570) 817446744 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (248788394101079326) 1971993745 2147483647).mpr (by norm_num))
theorem CirclePower206446 : (g^(206446:Nat)).val = (1590743989,468117258) := by
  exact circle_power_even 103223 817446744 1971993745 1590743989 468117258 CirclePower103223 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3220540151042923489) 1590743989 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3223999732077232560) 468117258 2147483647).mpr (by norm_num))
theorem CirclePower206447 : (g^(206447:Nat)).val = (823352856,2020120174) := by
  exact circle_power_odd 206446 1590743989 468117258 823352856 2020120174 CirclePower206446 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-593578214512853356) 823352856 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2017082186354416463) 2020120174 2147483647).mpr (by norm_num))
theorem CirclePower412894 : (g^(412894:Nat)).val = (971829872,784170976) := by
  exact circle_power_even 206447 823352856 2020120174 971829872 784170976 CirclePower206447 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3402975591918433540) 971829872 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3326543429452233888) 784170976 2147483647).mpr (by norm_num))
theorem CirclePower825788 : (g^(825788:Nat)).val = (1016946454,1524708793) := by
  exact circle_power_even 412894 971829872 784170976 1016946454 1524708793 CirclePower412894 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (329529180510743808) 1016946454 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1524161558464390144) 1524708793 2147483647).mpr (by norm_num))
theorem CirclePower825789 : (g^(825789:Nat)).val = (1306108229,1794995598) := by
  exact circle_power_odd 825788 1016946454 1524708793 1306108229 1794995598 CirclePower825788 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1933348774122166731) 1306108229 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1289500130079343228) 1794995598 2147483647).mpr (by norm_num))
theorem CirclePower1651578 : (g^(1651578:Nat)).val = (2077641034,861846775) := by
  exact circle_power_even 825789 1306108229 1794995598 2077641034 861846775 CirclePower825789 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1516090490977861163) 2077641034 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4688917043133151884) 861846775 2147483647).mpr (by norm_num))
theorem CirclePower3303156 : (g^(3303156:Nat)).val = (1627720183,1692675986) := by
  exact circle_power_even 1651578 2077641034 861846775 1627720183 1692675986 CirclePower1651578 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3573812402582688531) 1627720183 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3581216449521130700) 1692675986 2147483647).mpr (by norm_num))
theorem CirclePower6606312 : (g^(6606312:Nat)).val = (925228860,1414650207) := by
  exact circle_power_even 3303156 1627720183 1692675986 925228860 1414650207 CirclePower3303156 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-215678999435518707) 925228860 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5510405731383250876) 1414650207 2147483647).mpr (by norm_num))
theorem CirclePower13212624 : (g^(13212624:Nat)).val = (1401444919,254780100) := by
  exact circle_power_even 6606312 925228860 1414650207 1401444919 254780100 CirclePower6606312 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1145186764788243249) 1401444919 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2617750396642748040) 254780100 2147483647).mpr (by norm_num))
theorem CirclePower26425248 : (g^(26425248:Nat)).val = (897334304,553378288) := by
  exact circle_power_even 13212624 1401444919 254780100 897334304 553378288 CirclePower13212624 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1899134961634906561) 897334304 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (714120553214623800) 553378288 2147483647).mpr (by norm_num))
theorem CirclePower52850496 : (g^(52850496:Nat)).val = (1190182077,754031133) := by
  exact circle_power_even 26425248 897334304 553378288 1190182077 754031133 CirclePower26425248 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (498981323505353472) 1190182077 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (993130641822383104) 754031133 2147483647).mpr (by norm_num))
theorem CirclePower105700992 : (g^(105700992:Nat)).val = (1638821240,994670062) := by
  exact circle_power_even 52850496 1190182077 754031133 1638821240 994670062 CirclePower52850496 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (847970426878770240) 1638821240 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1794868679993206482) 994670062 2147483647).mpr (by norm_num))
theorem CirclePower211401984 : (g^(211401984:Nat)).val = (1895131063,693118718) := by
  exact circle_power_even 105700992 1638821240 994670062 1895131063 693118718 CirclePower105700992 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1696366524436053756) 1895131063 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3260172848795433760) 693118718 2147483647).mpr (by norm_num))
theorem CirclePower422803968 : (g^(422803968:Nat)).val = (1676943777,990826793) := by
  exact circle_power_even 211401984 1895131063 693118718 1676943777 990826793 CirclePower211401984 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3111108188705546445) 1676943777 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2627101625657074468) 990826793 2147483647).mpr (by norm_num))
theorem CirclePower845607936 : (g^(845607936:Nat)).val = (1723906508,1660148387) := by
  exact circle_power_even 422803968 1676943777 990826793 1723906508 1660148387 CirclePower422803968 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1830402697492360880) 1723906508 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3323121649212434322) 1660148387 2147483647).mpr (by norm_num))
theorem FirstGeometry16X : AspisWide.FinalEncoder.exactCircleX (K := WideExact) ⟨252307,by omega⟩ = (word 1723906508 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleX
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(845607936:Int)).val.1) = _
  rw [congrArg Prod.fst (first_circle_coordinates 845607936 1723906508 1660148387 CirclePower845607936)]
  rfl
#print axioms FirstGeometry16X
theorem FirstGeometry16Y : AspisWide.FinalEncoder.exactCircleY (K := WideExact) ⟨252307,by omega⟩ = (word 1660148387 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleY
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(845607936:Int)).val.2) = _
  rw [congrArg Prod.snd (first_circle_coordinates 845607936 1723906508 1660148387 CirclePower845607936)]
  rfl
#print axioms FirstGeometry16Y
end AspisRefine.PinnedArithmetic
