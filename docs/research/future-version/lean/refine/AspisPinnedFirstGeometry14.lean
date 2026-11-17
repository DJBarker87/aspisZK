import AspisPinnedFirstGeometry13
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
theorem CirclePower128 : (g^(128:Nat)).val = (212706801,1223819887) := by
  exact circle_power_even 64 2042371533 1362265296 212706801 1223819887 CirclePower64 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2315514742122802473) 212706801 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5564503721888437536) 1223819887 2147483647).mpr (by norm_num))
theorem CirclePower129 : (g^(129:Nat)).val = (635733977,1147342686) := by
  exact circle_power_odd 128 212706801 1223819887 635733977 1147342686 CirclePower128 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1551818085513110399) 635733977 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (269714740948147997) 1147342686 2147483647).mpr (by norm_num))
theorem CirclePower258 : (g^(258:Nat)).val = (262969597,504539214) := by
  exact circle_power_even 129 635733977 1147342686 262969597 504539214 CirclePower129 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-912237549605458067) 262969597 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1458809457505284444) 504539214 2147483647).mpr (by norm_num))
theorem CirclePower259 : (g^(259:Nat)).val = (1417755116,754235764) := by
  exact circle_power_odd 258 262969597 504539214 1417755116 754235764 CirclePower258 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-639761687993187928) 1417755116 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (333448559094623759) 754235764 2147483647).mpr (by norm_num))
theorem CirclePower518 : (g^(518:Nat)).val = (158998553,537890622) := by
  exact circle_power_even 259 1417755116 754235764 158998553 537890622 CirclePower259 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1441157981247509760) 158998553 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2138643226162337248) 537890622 2147483647).mpr (by norm_num))
theorem CirclePower519 : (g^(519:Nat)).val = (400659726,2097129535) := by
  exact circle_power_odd 518 158998553 537890622 400659726 2097129535 CirclePower518 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-682051667858826800) 400659726 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (201612046119673363) 2097129535 2147483647).mpr (by norm_num))
theorem CirclePower1038 : (g^(1038:Nat)).val = (1135859654,87176005) := by
  exact circle_power_even 519 400659726 2097129535 1135859654 87176005 CirclePower519 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-4237424070530921149) 1135859654 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1680470689759214820) 87176005 2147483647).mpr (by norm_num))
theorem CirclePower1039 : (g^(1039:Nat)).val = (1855682411,802163267) := by
  exact circle_power_odd 1038 1135859654 87176005 1855682411 802163267 CirclePower1038 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-110540202750187807) 1855682411 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1440283470715041252) 802163267 2147483647).mpr (by norm_num))
theorem CirclePower2078 : (g^(2078:Nat)).val = (1303720345,892769461) := by
  exact circle_power_even 1039 1855682411 802163267 1303720345 892769461 CirclePower1039 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2800091303570659632) 1303720345 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2977120530644393474) 892769461 2147483647).mpr (by norm_num))
theorem CirclePower4156 : (g^(4156:Nat)).val = (1246092086,1790532829) := by
  exact circle_power_even 2078 1303720345 892769461 1246092086 1790532829 CirclePower2078 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (902649427472688504) 1246092086 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2327843419400768090) 1790532829 2147483647).mpr (by norm_num))
theorem CirclePower8312 : (g^(8312:Nat)).val = (332707316,2048007168) := by
  exact circle_power_even 4156 1246092086 1790532829 332707316 2048007168 CirclePower4156 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1653262324934911845) 332707316 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4462337575880182588) 2048007168 2147483647).mpr (by norm_num))
theorem CirclePower16624 : (g^(16624:Nat)).val = (822800415,1408268121) := by
  exact circle_power_even 8312 332707316 2048007168 822800415 1408268121 CirclePower8312 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-4083639202059456368) 822800415 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1362773936028082176) 1408268121 2147483647).mpr (by norm_num))
theorem CirclePower16625 : (g^(16625:Nat)).val = (1043984738,949898907) := by
  exact circle_power_odd 16624 822800415 1408268121 1043984738 949898907 CirclePower16624 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1785700625736393753) 1043984738 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1043320657005842787) 949898907 2147483647).mpr (by norm_num))
theorem CirclePower33250 : (g^(33250:Nat)).val = (1861995306,893821787) := by
  exact circle_power_even 16625 1043984738 949898907 1861995306 893821787 CirclePower16625 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (187596199657133995) 1861995306 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1983359923101762732) 893821787 2147483647).mpr (by norm_num))
theorem CirclePower66500 : (g^(66500:Nat)).val = (2074390216,1729425096) := by
  exact circle_power_even 33250 1861995306 893821787 2074390216 1729425096 CirclePower33250 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2668109132650160267) 2074390216 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3328583943589063644) 1729425096 2147483647).mpr (by norm_num))
theorem CirclePower66501 : (g^(66501:Nat)).val = (1619589054,1387434359) := by
  exact circle_power_odd 66500 2074390216 1729425096 1619589054 1387434359 CirclePower66500 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2192931464572129576) 1619589054 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2630351322862373960) 1387434359 2147483647).mpr (by norm_num))
theorem CirclePower133002 : (g^(133002:Nat)).val = (1692167778,552625259) := by
  exact circle_power_even 66501 1619589054 1387434359 1692167778 552625259 CirclePower66501 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (698094603302874035) 1692167778 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4494147001959812772) 552625259 2147483647).mpr (by norm_num))
theorem CirclePower133003 : (g^(133003:Nat)).val = (1387836909,5823470) := by
  exact circle_power_odd 133002 1692167778 552625259 1387836909 5823470 CirclePower133002 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-700735358716101601) 1387836909 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2145688750108889812) 5823470 2147483647).mpr (by norm_num))
theorem CirclePower266006 : (g^(266006:Nat)).val = (517825049,1779997929) := by
  exact circle_power_even 133003 1387836909 5823470 517825049 1779997929 CirclePower133003 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1926057373179833381) 517825049 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (16164053208908460) 1779997929 2147483647).mpr (by norm_num))
theorem CirclePower532012 : (g^(532012:Nat)).val = (1348785826,1248170668) := by
  exact circle_power_even 266006 517825049 1779997929 1348785826 1248170668 CirclePower266006 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2900249845872436640) 1348785826 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1843455029608647042) 1248170668 2147483647).mpr (by norm_num))
theorem CirclePower532013 : (g^(532013:Nat)).val = (775438837,1141199281) := by
  exact circle_power_odd 532012 1348785826 1248170668 775438837 1141199281 CirclePower532012 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1582695161448236112) 775438837 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1710276376559162134) 1141199281 2147483647).mpr (by norm_num))
theorem CirclePower1064026 : (g^(1064026:Nat)).val = (297646389,1882840130) := by
  exact circle_power_even 532013 775438837 1141199281 297646389 1882840130 CirclePower532013 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-701030409027004392) 297646389 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1769860486487752394) 1882840130 2147483647).mpr (by norm_num))
theorem CirclePower2128052 : (g^(2128052:Nat)).val = (359286465,886875512) := by
  exact circle_power_even 1064026 297646389 1882840130 359286465 886875512 CirclePower1064026 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3456493582253677579) 359286465 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1120841131517581140) 886875512 2147483647).mpr (by norm_num))
theorem CirclePower4256104 : (g^(4256104:Nat)).val = (837724650,675237150) := by
  exact circle_power_even 2128052 359286465 886875512 837724650 675237150 CirclePower2128052 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-657461409853065919) 837724650 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (637284735203090160) 675237150 2147483647).mpr (by norm_num))
theorem CirclePower8512208 : (g^(8512208:Nat)).val = (246579703,649667620) := by
  exact circle_power_even 4256104 837724650 675237150 246579703 649667620 CirclePower4256104 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (245837380477500000) 246579703 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1131325610301495000) 649667620 2147483647).mpr (by norm_num))
theorem CirclePower17024416 : (g^(17024416:Nat)).val = (105759585,178554607) := by
  exact circle_power_even 8512208 246579703 649667620 105759585 178554607 CirclePower8512208 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-361266466544896191) 105759585 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (320389697576633720) 178554607 2147483647).mpr (by norm_num))
theorem CirclePower34048832 : (g^(34048832:Nat)).val = (1401735327,386971188) := by
  exact circle_power_even 17024416 105759585 178554607 1401735327 386971188 CirclePower17024416 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-20696657861552224) 1401735327 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (37767722272316190) 386971188 2147483647).mpr (by norm_num))
theorem CirclePower68097664 : (g^(68097664:Nat)).val = (928252814,1651506623) := by
  exact circle_power_even 34048832 1401735327 386971188 928252814 1651506623 CirclePower34048832 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1815115226617665585) 928252814 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1084862369501516952) 1651506623 2147483647).mpr (by norm_num))
theorem CirclePower136195328 : (g^(136195328:Nat)).val = (1649285612,1084321897) := by
  exact circle_power_even 68097664 928252814 1651506623 1649285612 1084321897 CirclePower68097664 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1865820839113945533) 1649285612 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3066031340278774244) 1084321897 2147483647).mpr (by norm_num))
theorem CirclePower272390656 : (g^(272390656:Nat)).val = (333410770,2027804327) := by
  exact circle_power_even 136195328 1649285612 1084321897 333410770 2027804327 CirclePower136195328 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1544389053636535935) 333410770 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3576713006997291928) 2027804327 2147483647).mpr (by norm_num))
theorem CirclePower544781312 : (g^(544781312:Nat)).val = (1528420409,166555554) := by
  exact circle_power_even 272390656 333410770 2027804327 1528420409 166555554 CirclePower272390656 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-4000827647047930029) 1528420409 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1352183604148803580) 166555554 2147483647).mpr (by norm_num))
theorem FirstGeometry14X : AspisWide.FinalEncoder.exactCircleX (K := WideExact) ⟨214913,by omega⟩ = (word 1528420409 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleX
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(544781312:Int)).val.1) = _
  rw [congrArg Prod.fst (first_circle_coordinates 544781312 1528420409 166555554 CirclePower544781312)]
  rfl
#print axioms FirstGeometry14X
theorem FirstGeometry14Y : AspisWide.FinalEncoder.exactCircleY (K := WideExact) ⟨214913,by omega⟩ = (word 166555554 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleY
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(544781312:Int)).val.2) = _
  rw [congrArg Prod.snd (first_circle_coordinates 544781312 1528420409 166555554 CirclePower544781312)]
  rfl
#print axioms FirstGeometry14Y
end AspisRefine.PinnedArithmetic
