import AspisPinnedFirstGeometry16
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
theorem CirclePower125 : (g^(125:Nat)).val = (228087554,1931649501) := by
  exact circle_power_odd 124 264684109 401121384 228087554 1931649501 CirclePower124 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-508626656840754814) 228087554 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (335622580374463475) 1931649501 2147483647).mpr (by norm_num))
theorem CirclePower250 : (g^(250:Nat)).val = (1254622717,393467164) := by
  exact circle_power_even 125 228087554 1931649501 1254622717 393467164 CirclePower125 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3679245862423846085) 1254622717 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (881170419736821108) 393467164 2147483647).mpr (by norm_num))
theorem CirclePower251 : (g^(251:Nat)).val = (1126878156,83731982) := by
  exact circle_power_odd 250 1254622717 393467164 1126878156 83731982 CirclePower250 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-498921013405034538) 1126878156 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1590876439347317419) 83731982 2147483647).mpr (by norm_num))
theorem CirclePower502 : (g^(502:Nat)).val = (1490553968,258980480) := by
  exact circle_power_even 251 1126878156 83731982 1490553968 258980480 CirclePower251 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1262843333660312012) 1490553968 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (188711482948770384) 258980480 2147483647).mpr (by norm_num))
theorem CirclePower1004 : (g^(1004:Nat)).val = (1988779399,1219292293) := by
  exact circle_power_even 502 1490553968 258980480 1988779399 1219292293 CirclePower502 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2154680242499514624) 1988779399 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (772048764197089280) 1219292293 2147483647).mpr (by norm_num))
theorem CirclePower2008 : (g^(2008:Nat)).val = (855514728,1815742830) := by
  exact circle_power_even 1004 1988779399 1219292293 855514728 1815742830 CirclePower1004 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2468569802117603352) 855514728 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4849806787355743814) 1815742830 2147483647).mpr (by norm_num))
theorem CirclePower2009 : (g^(2009:Nat)).val = (1220963495,1127439549) := by
  exact circle_power_odd 2008 855514728 1815742830 1220963495 1127439549 CirclePower2008 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2302383374256449634) 1220963495 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1084802793486114804) 1127439549 2147483647).mpr (by norm_num))
theorem CirclePower4018 : (g^(4018:Nat)).val = (866354570,336107496) := by
  exact circle_power_even 2009 1220963495 1127439549 866354570 336107496 CirclePower2009 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (219631919473291624) 866354570 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2753125064296527510) 336107496 2147483647).mpr (by norm_num))
theorem CirclePower8036 : (g^(8036:Nat)).val = (1215535976,2025119452) := by
  exact circle_power_even 4018 866354570 336107496 1215535976 2025119452 CirclePower4018 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (637601992092494884) 1215535976 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (582376530341713440) 2025119452 2147483647).mpr (by norm_num))
theorem CirclePower16072 : (g^(16072:Nat)).val = (1301488381,455147411) := by
  exact circle_power_even 8036 1215535976 2025119452 1301488381 455147411 CirclePower8036 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2623581085918507728) 1301488381 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4923211099206810304) 455147411 2147483647).mpr (by norm_num))
theorem CirclePower16073 : (g^(16073:Nat)).val = (188345205,800034212) := by
  exact circle_power_odd 16072 1301488381 455147411 188345205 800034212 CirclePower16072 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-577132295752863491) 188345205 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1650302655515423385) 800034212 2147483647).mpr (by norm_num))
theorem CirclePower32146 : (g^(32146:Nat)).val = (55321676,401073162) := by
  exact circle_power_even 16073 188345205 800034212 55321676 401073162 CirclePower16073 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-604580824123968919) 55321676 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (301365215332306920) 401073162 2147483647).mpr (by norm_num))
theorem CirclePower32147 : (g^(32147:Nat)).val = (573610363,1014072699) := by
  exact circle_power_odd 32146 55321676 401073162 573610363 1014072699 CirclePower32146 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-508565511193350974) 573610363 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (70148540038321672) 1014072699 2147483647).mpr (by norm_num))
theorem CirclePower64294 : (g^(64294:Nat)).val = (1049381419,554532659) := by
  exact circle_power_even 32147 573610363 1014072699 1049381419 554532659 CirclePower32147 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-699314590316152832) 1049381419 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1163365217963559474) 554532659 2147483647).mpr (by norm_num))
theorem CirclePower64295 : (g^(64295:Nat)).val = (2103475035,1488141212) := by
  exact circle_power_odd 64294 1049381419 554532659 2103475035 1488141212 CirclePower64294 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-703153965752864519) 2103475035 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1330628047237582155) 1488141212 2147483647).mpr (by norm_num))
theorem CirclePower128590 : (g^(128590:Nat)).val = (821991425,91754790) := by
  exact circle_power_even 64295 2103475035 1488141212 821991425 91754790 CirclePower64295 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2210042956015422281) 821991425 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6260535775993284840) 91754790 2147483647).mpr (by norm_num))
theorem CirclePower257180 : (g^(257180:Nat)).val = (1576810698,1793396905) := by
  exact circle_power_even 128590 821991425 91754790 1576810698 1793396905 CirclePower128590 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (667250961285586525) 1576810698 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (150843301165351500) 1793396905 2147483647).mpr (by norm_num))
theorem CirclePower514360 : (g^(514360:Nat)).val = (1184294354,477780918) := by
  exact circle_power_even 257180 1576810698 1793396905 1184294354 477780918 CirclePower257180 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-729940481536331821) 1184294354 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5655694851128179380) 477780918 2147483647).mpr (by norm_num))
theorem CirclePower1028720 : (g^(1028720:Nat)).val = (1051605771,1099107313) := by
  exact circle_power_even 514360 1184294354 477780918 1051605771 1099107313 CirclePower514360 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1174278511311354592) 1051605771 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1131666487272673944) 1099107313 2147483647).mpr (by norm_num))
theorem CirclePower1028721 : (g^(1028721:Nat)).val = (1349217983,42350769) := by
  exact circle_power_odd 1028720 1051605771 1099107313 1349217983 42350769 CirclePower1028720 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1393681065526550057) 1349217983 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1333448552961245159) 42350769 2147483647).mpr (by norm_num))
theorem CirclePower2057442 : (g^(2057442:Nat)).val = (741518902,606255040) := by
  exact circle_power_even 1028721 1349217983 42350769 741518902 606255040 CirclePower1028721 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1818595578015696928) 741518902 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (114280838257357854) 606255040 2147483647).mpr (by norm_num))
theorem CirclePower4114884 : (g^(4114884:Nat)).val = (1171308147,1348665552) := by
  exact circle_power_even 2057442 741518902 606255040 1171308147 1348665552 CirclePower2057442 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (182305108497884004) 1171308147 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (899099143185532160) 1348665552 2147483647).mpr (by norm_num))
theorem CirclePower8229768 : (g^(8229768:Nat)).val = (1497797329,2010671289) := by
  exact circle_power_even 4114884 1171308147 1348665552 1497797329 2010671289 CirclePower4114884 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-446935995922891095) 1497797329 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3159405897271704288) 2010671289 2147483647).mpr (by norm_num))
theorem CirclePower16459536 : (g^(16459536:Nat)).val = (1569108841,354884436) := by
  exact circle_power_even 8229768 1497797329 2010671289 1569108841 354884436 CirclePower8229768 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1799402193649387280) 1569108841 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6023156172322374162) 354884436 2147483647).mpr (by norm_num))
theorem CirclePower32919072 : (g^(32919072:Nat)).val = (1006409484,1294285771) := by
  exact circle_power_even 16459536 1569108841 354884436 1006409484 1294285771 CirclePower16459536 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2336159591989325185) 1006409484 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1113704612121797352) 1294285771 2147483647).mpr (by norm_num))
theorem CirclePower65838144 : (g^(65838144:Nat)).val = (968354948,972939477) := by
  exact circle_power_even 32919072 1006409484 1294285771 968354948 972939477 CirclePower32919072 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-662315607527918185) 968354948 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2605162949881304328) 972939477 2147483647).mpr (by norm_num))
theorem CirclePower131676288 : (g^(131676288:Nat)).val = (1116009978,1663784996) := by
  exact circle_power_even 65838144 968354948 972939477 1116009978 1663784996 CirclePower65838144 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-8899920588950825) 1116009978 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1884301513314964392) 1663784996 2147483647).mpr (by norm_num))
theorem CirclePower263352576 : (g^(263352576:Nat)).val = (1098137557,59754433) := by
  exact circle_power_even 131676288 1116009978 1663784996 1098137557 59754433 CirclePower131676288 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1522702241919159532) 1098137557 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3713601313565380176) 59754433 2147483647).mpr (by norm_num))
theorem CirclePower526705152 : (g^(526705152:Nat)).val = (1758856001,1042277425) := by
  exact circle_power_even 263352576 1098137557 59754433 1758856001 1042277425 CirclePower263352576 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1202335501830776760) 1758856001 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (131237174149080362) 1042277425 2147483647).mpr (by norm_num))
theorem CirclePower1053410304 : (g^(1053410304:Nat)).val = (757564219,54171518) := by
  exact circle_power_even 526705152 1758856001 1042277425 757564219 54171518 CirclePower526705152 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2007232201589081376) 757564219 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3666431807336154850) 54171518 2147483647).mpr (by norm_num))
theorem FirstGeometry17X : AspisWide.FinalEncoder.exactCircleX (K := WideExact) ⟨58591,by omega⟩ = (word 757564219 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleX
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(1053410304:Int)).val.1) = _
  rw [congrArg Prod.fst (first_circle_coordinates 1053410304 757564219 54171518 CirclePower1053410304)]
  rfl
#print axioms FirstGeometry17X
theorem FirstGeometry17Y : AspisWide.FinalEncoder.exactCircleY (K := WideExact) ⟨58591,by omega⟩ = (word 54171518 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleY
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(1053410304:Int)).val.2) = _
  rw [congrArg Prod.snd (first_circle_coordinates 1053410304 757564219 54171518 CirclePower1053410304)]
  rfl
#print axioms FirstGeometry17Y
end AspisRefine.PinnedArithmetic
