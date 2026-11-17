import AspisPinnedFirstGeometry09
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
theorem CirclePower260 : (g^(260:Nat)).val = (1113083573,364920195) := by
  exact circle_power_even 130 182745460 1218067210 1113083573 364920195 CirclePower130 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1450291824926572500) 1113083573 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (445192505204733200) 364920195 2147483647).mpr (by norm_num))
theorem CirclePower520 : (g^(520:Nat)).val = (1443640351,1408176577) := by
  exact circle_power_even 260 1113083573 364920195 1443640351 1408176577 CirclePower260 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1105788291763608304) 1443640351 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (812373349020913470) 1408176577 2147483647).mpr (by norm_num))
theorem CirclePower521 : (g^(521:Nat)).val = (1078934384,1388093126) := by
  exact circle_power_odd 520 1443640351 1408176577 1078934384 1388093126 CirclePower520 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1785584545620389169) 1078934384 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1830553036044223027) 1388093126 2147483647).mpr (by norm_num))
theorem CirclePower1042 : (g^(1042:Nat)).val = (980974326,663829937) := by
  exact circle_power_even 521 1078934384 1388093126 980974326 663829937 CirclePower521 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-762703121470992420) 980974326 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2995322803670888768) 663829937 2147483647).mpr (by norm_num))
theorem CirclePower1043 : (g^(1043:Nat)).val = (2106936225,1708992998) := by
  exact circle_power_odd 1042 980974326 663829937 2106936225 1708992998 CirclePower1042 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-841744206615396499) 2106936225 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1243887044755116172) 1708992998 2147483647).mpr (by norm_num))
theorem CirclePower2086 : (g^(2086:Nat)).val = (703595060,1616448615) := by
  exact circle_power_even 1043 2106936225 1708992998 703595060 1616448615 CirclePower1043 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1518523189004222621) 703595060 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7201478511515105100) 1616448615 2147483647).mpr (by norm_num))
theorem CirclePower2087 : (g^(2087:Nat)).val = (856786343,1598854761) := by
  exact circle_power_odd 2086 703595060 1616448615 856786343 1598854761 CirclePower2086 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2049675953684785025) 856786343 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (892166857917291610) 1598854761 2147483647).mpr (by norm_num))
theorem CirclePower4174 : (g^(4174:Nat)).val = (1219090351,103970358) := by
  exact circle_power_even 2087 856786343 1598854761 1219090351 103970358 CirclePower2087 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1822253709221053472) 1219090351 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2739753847330658046) 103970358 2147483647).mpr (by norm_num))
theorem CirclePower8348 : (g^(8348:Nat)).val = (671791941,903973107) := by
  exact circle_power_even 4174 1219090351 103970358 671791941 903973107 CirclePower4174 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1475371448558655037) 671791941 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (253498520455631316) 903973107 2147483647).mpr (by norm_num))
theorem CirclePower16696 : (g^(16696:Nat)).val = (231812372,1314444156) := by
  exact circle_power_even 8348 671791941 903973107 231812372 1314444156 CirclePower8348 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-365862966186685968) 231812372 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1214563696326661374) 1314444156 2147483647).mpr (by norm_num))
theorem CirclePower33392 : (g^(33392:Nat)).val = (1479260441,1906098070) := by
  exact circle_power_even 16696 231812372 1314444156 1479260441 1906098070 CirclePower16696 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1674026463430285952) 1479260441 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (609408835327796064) 1906098070 2147483647).mpr (by norm_num))
theorem CirclePower66784 : (g^(66784:Nat)).val = (1106158533,1450007713) := by
  exact circle_power_even 33392 1479260441 1906098070 1106158533 1450007713 CirclePower33392 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1444998400150210419) 1106158533 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5639230943234897740) 1450007713 2147483647).mpr (by norm_num))
theorem CirclePower133568 : (g^(133568:Nat)).val = (772612525,514517943) := by
  exact circle_power_even 66784 1106158533 1450007713 772612525 514517943 CirclePower66784 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-878935667630778280) 772612525 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3207876809301530058) 514517943 2147483647).mpr (by norm_num))
theorem CirclePower267136 : (g^(267136:Nat)).val = (1495466219,1315891100) := by
  exact circle_power_even 133568 772612525 514517943 1495466219 1315891100 CirclePower133568 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (332201400117924376) 1495466219 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (795046014198072150) 1315891100 2147483647).mpr (by norm_num))
theorem CirclePower534272 : (g^(534272:Nat)).val = (1219173668,964843588) := by
  exact circle_power_even 267136 1495466219 1315891100 1219173668 964843588 CirclePower267136 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (504849825110945961) 1219173668 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3935741375865501800) 964843588 2147483647).mpr (by norm_num))
theorem CirclePower534273 : (g^(534273:Nat)).val = (713356799,1419390539) := by
  exact circle_power_odd 534272 1219173668 964843588 713356799 1419390539 CirclePower534272 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1223433074491393588) 713356799 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1545926627243963940) 1419390539 2147483647).mpr (by norm_num))
theorem CirclePower1068546 : (g^(1068546:Nat)).val = (720617242,961591546) := by
  exact circle_power_even 534273 713356799 1419390539 720617242 961591546 CirclePower534273 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1505791579523184120) 720617242 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2025063782863849322) 961591546 2147483647).mpr (by norm_num))
theorem CirclePower2137092 : (g^(2137092:Nat)).val = (1624975466,1904075214) := by
  exact circle_power_even 1068546 720617242 961591546 1624975466 1904075214 CirclePower1068546 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-405369091870983552) 1624975466 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1385878895618072264) 1904075214 2147483647).mpr (by norm_num))
theorem CirclePower4274184 : (g^(4274184:Nat)).val = (1779367806,1426379705) := by
  exact circle_power_even 2137092 1624975466 1904075214 1779367806 1426379705 CirclePower2137092 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-984957155467228640) 1779367806 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6188151016337399448) 1426379705 2147483647).mpr (by norm_num))
theorem CirclePower8548368 : (g^(8548368:Nat)).val = (1095382493,933946172) := by
  exact circle_power_even 4274184 1779367806 1426379705 1095382493 933946172 CirclePower4274184 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1131590726193366611) 1095382493 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5076108252417554460) 933946172 2147483647).mpr (by norm_num))
theorem CirclePower17096736 : (g^(17096736:Nat)).val = (349017351,1855801553) := by
  exact circle_power_even 8548368 1095382493 933946172 349017351 1855801553 CirclePower8548368 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (327607353777441465) 349017351 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2046056572426333592) 1855801553 2147483647).mpr (by norm_num))
theorem CirclePower34193472 : (g^(34193472:Nat)).val = (1051811301,235650447) := by
  exact circle_power_even 17096736 349017351 1855801553 1051811301 235650447 CirclePower17096736 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3322186292818154608) 1051811301 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1295413884019492206) 235650447 2147483647).mpr (by norm_num))
theorem CirclePower68386944 : (g^(68386944:Nat)).val = (127790889,440095884) := by
  exact circle_power_even 34193472 1051811301 235650447 127790889 440095884 CirclePower34193472 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1050775879740012792) 127790889 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (495719606480603094) 440095884 2147483647).mpr (by norm_num))
theorem CirclePower136773888 : (g^(136773888:Nat)).val = (1817656110,230012329) := by
  exact circle_power_even 68386944 127790889 440095884 1817656110 230012329 CirclePower68386944 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-177353875802331135) 1817656110 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (112480488523201752) 230012329 2147483647).mpr (by norm_num))
theorem CirclePower273547776 : (g^(273547776:Nat)).val = (1699436328,1461485817) := by
  exact circle_power_even 136773888 1817656110 230012329 1699436328 1461485817 CirclePower136773888 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3250968062728327859) 1699436328 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (836166630364360380) 1461485817 2147483647).mpr (by norm_num))
theorem CirclePower547095552 : (g^(547095552:Nat)).val = (512397383,777458530) := by
  exact circle_power_even 273547776 1699436328 1461485817 512397383 777458530 CirclePower273547776 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (752143039633966095) 512397383 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4967404180533119952) 777458530 2147483647).mpr (by norm_num))
theorem FirstGeometry10X : AspisWide.FinalEncoder.exactCircleX (K := WideExact) ⟨3649,by omega⟩ = (word 512397383 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleX
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(547095552:Int)).val.1) = _
  rw [congrArg Prod.fst (first_circle_coordinates 547095552 512397383 777458530 CirclePower547095552)]
  rfl
#print axioms FirstGeometry10X
theorem FirstGeometry10Y : AspisWide.FinalEncoder.exactCircleY (K := WideExact) ⟨3649,by omega⟩ = (word 777458530 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleY
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(547095552:Int)).val.2) = _
  rw [congrArg Prod.snd (first_circle_coordinates 547095552 512397383 777458530 CirclePower547095552)]
  rfl
#print axioms FirstGeometry10Y
end AspisRefine.PinnedArithmetic
