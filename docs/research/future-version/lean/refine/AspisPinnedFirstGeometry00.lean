import AspisPinnedSecondGeometry21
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
theorem CirclePower237 : (g^(237:Nat)).val = (1434289749,1293959886) := by
  exact circle_power_odd 236 1882349838 1929949081 1434289749 1293959886 CirclePower236 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2447198248731284987) 1434289749 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2386841853466032836) 1293959886 2147483647).mpr (by norm_num))
theorem CirclePower474 : (g^(474:Nat)).val = (1093702517,1838031466) := by
  exact circle_power_even 237 1434289749 1293959886 1093702517 1838031466 CirclePower237 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (382854897509350005) 1093702517 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3711826800214017228) 1838031466 2147483647).mpr (by norm_num))
theorem CirclePower948 : (g^(948:Nat)).val = (1476786005,180925149) := by
  exact circle_power_even 474 1093702517 1838031466 1476786005 180925149 CirclePower474 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2182174474313973867) 1476786005 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4020519281378799844) 180925149 2147483647).mpr (by norm_num))
theorem CirclePower1896 : (g^(1896:Nat)).val = (161393962,1843672076) := by
  exact circle_power_even 948 1476786005 180925149 161393962 1843672076 CirclePower948 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2148162995023187824) 161393962 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (534375455991479490) 1843672076 2147483647).mpr (by norm_num))
theorem CirclePower1897 : (g^(1897:Nat)).val = (228907610,33878015) := by
  exact circle_power_odd 1896 161393962 1843672076 228907610 33878015 CirclePower1896 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2337797989780166624) 228907610 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (204649455664156878) 33878015 2147483647).mpr (by norm_num))
theorem CirclePower3794 : (g^(3794:Nat)).val = (1174630557,962412438) := by
  exact circle_power_even 1897 228907610 33878015 1174630557 962412438 CirclePower1897 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (51250974015571875) 1174630557 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (15509870890388300) 962412438 2147483647).mpr (by norm_num))
theorem CirclePower3795 : (g^(3795:Nat)).val = (1907586645,771373174) := by
  exact circle_power_odd 3794 1174630557 962412438 1907586645 771373174 CirclePower3794 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1220350347636993360) 1907586645 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1489445435857900287) 771373174 2147483647).mpr (by norm_num))
theorem CirclePower7590 : (g^(7590:Nat)).val = (1092657545,652803813) := by
  exact circle_power_even 3795 1907586645 771373174 1092657545 652803813 CirclePower3795 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3043870234615521749) 1092657545 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2942922330067322460) 652803813 2147483647).mpr (by norm_num))
theorem CirclePower15180 : (g^(15180:Nat)).val = (1990299490,1624593583) := by
  exact circle_power_even 7590 1092657545 652803813 1990299490 1624593583 CirclePower7590 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (767747692378088056) 1990299490 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1426582023358438170) 1624593583 2147483647).mpr (by norm_num))
theorem CirclePower15181 : (g^(15181:Nat)).val = (139108462,1267000391) := by
  exact circle_power_odd 15180 1990299490 1624593583 139108462 1267000391 CirclePower15180 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2060003866833332829) 139108462 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2523723287880057436) 1267000391 2147483647).mpr (by norm_num))
theorem CirclePower30362 : (g^(30362:Nat)).val = (156655015,1986107522) := by
  exact circle_power_even 15181 139108462 1267000391 156655015 1986107522 CirclePower15181 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1585938826594147437) 156655015 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (352500951490817284) 1986107522 2147483647).mpr (by norm_num))
theorem CirclePower60724 : (g^(60724:Nat)).val = (441074884,146859886) := by
  exact circle_power_even 30362 156655015 1986107522 441074884 146859886 CirclePower30362 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3920082295220330259) 441074884 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (622267407301045660) 146859886 2147483647).mpr (by norm_num))
theorem CirclePower60725 : (g^(60725:Nat)).val = (56505856,910554648) := by
  exact circle_power_odd 60724 441074884 146859886 56505856 910554648 CirclePower60724 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-186220070890282410) 56505856 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (559288168034073304) 910554648 2147483647).mpr (by norm_num))
theorem CirclePower121450 : (g^(121450:Nat)).val = (1727356861,1347243029) := by
  exact circle_power_even 60725 56505856 910554648 1727356861 1347243029 CirclePower60725 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-825916855232111168) 1727356861 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (102903339640037376) 1347243029 2147483647).mpr (by norm_num))
theorem CirclePower242900 : (g^(242900:Nat)).val = (616657150,1308294731) := by
  exact circle_power_even 121450 1727356861 1347243029 616657150 1308294731 CirclePower121450 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1168697946054678480) 616657150 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4654338979155143938) 1308294731 2147483647).mpr (by norm_num))
theorem CirclePower485800 : (g^(485800:Nat)).val = (382885843,242294386) := by
  exact circle_power_even 242900 616657150 1308294731 382885843 242294386 CirclePower242900 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1331369062516239861) 382885843 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1613538600356953300) 242294386 2147483647).mpr (by norm_num))
theorem CirclePower971600 : (g^(971600:Nat)).val = (1144513847,1396647726) := by
  exact circle_power_even 485800 382885843 242294386 1144513847 1396647726 CirclePower485800 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (87894999282703653) 1144513847 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (185542180475554796) 1396647726 2147483647).mpr (by norm_num))
theorem CirclePower971601 : (g^(971601:Nat)).val = (1952724712,354813371) := by
  exact circle_power_odd 971600 1144513847 1396647726 1952724712 354813371 CirclePower971600 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1770965826845036804) 1952724712 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1451257092376508533) 354813371 2147483647).mpr (by norm_num))
theorem CirclePower1943202 : (g^(1943202:Nat)).val = (901335157,2011385568) := by
  exact circle_power_even 971601 1952724712 354813371 901335157 2011385568 CirclePower971601 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3687241272615099303) 901335157 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1385705675399448304) 2011385568 2147483647).mpr (by norm_num))
theorem CirclePower3886404 : (g^(3886404:Nat)).val = (743506778,377973469) := by
  exact circle_power_even 1943202 901335157 2011385568 743506778 377973469 CirclePower1943202 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3233266837914467975) 743506778 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3625865053441628352) 377973469 2147483647).mpr (by norm_num))
theorem CirclePower7772808 : (g^(7772808:Nat)).val = (1018053231,724299629) := by
  exact circle_power_even 3886404 743506778 377973469 1018053231 724299629 CirclePower3886404 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (409938385664047323) 1018053231 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (562051672211345764) 724299629 2147483647).mpr (by norm_num))
theorem CirclePower15545616 : (g^(15545616:Nat)).val = (164327243,1353224511) := by
  exact circle_power_even 7772808 1018053231 724299629 164327243 1353224511 CirclePower7772808 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (511822428580001720) 164327243 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1474751155031102598) 1353224511 2147483647).mpr (by norm_num))
theorem CirclePower31091232 : (g^(31091232:Nat)).val = (1881669092,1157354566) := by
  exact circle_power_even 15545616 164327243 1353224511 1881669092 1157354566 CirclePower15545616 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1804213134379208072) 1881669092 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (444743306105306346) 1157354566 2147483647).mpr (by norm_num))
theorem CirclePower62182464 : (g^(62182464:Nat)).val = (1930753979,140265290) := by
  exact circle_power_even 31091232 1881669092 1157354566 1930753979 140265290 CirclePower31091232 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2201208980347056108) 1930753979 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4355516630654548144) 140265290 2147483647).mpr (by norm_num))
theorem CirclePower124364928 : (g^(124364928:Nat)).val = (483665497,1996062567) := by
  exact circle_power_even 62182464 1930753979 140265290 483665497 1996062567 CirclePower62182464 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3708136575845548341) 483665497 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (541635533566177820) 1996062567 2147483647).mpr (by norm_num))
theorem CirclePower248729856 : (g^(248729856:Nat)).val = (256472749,192721691) := by
  exact circle_power_even 124364928 483665497 1996062567 256472749 192721691 CirclePower124364928 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3750333458390372480) 256472749 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1930853187022301598) 192721691 2147483647).mpr (by norm_num))
theorem CirclePower497459712 : (g^(497459712:Nat)).val = (1526900165,1305174017) := by
  exact circle_power_even 248729856 256472749 192721691 1526900165 1305174017 CirclePower248729856 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (28636620797717520) 1526900165 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (98855723765397118) 1305174017 2147483647).mpr (by norm_num))
theorem CirclePower994919424 : (g^(994919424:Nat)).val = (574790326,157773799) := by
  exact circle_power_even 497459712 1526900165 1305174017 574790326 157773799 CirclePower497459712 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (627944899225110936) 574790326 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3985740843822025610) 157773799 2147483647).mpr (by norm_num))
theorem FirstGeometry00X : AspisWide.FinalEncoder.exactCircleX (K := WideExact) ⟨44215,by omega⟩ = (word 574790326 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleX
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(994919424:Int)).val.1) = _
  rw [congrArg Prod.fst (first_circle_coordinates 994919424 574790326 157773799 CirclePower994919424)]
  rfl
#print axioms FirstGeometry00X
theorem FirstGeometry00Y : AspisWide.FinalEncoder.exactCircleY (K := WideExact) ⟨44215,by omega⟩ = (word 157773799 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleY
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(994919424:Int)).val.2) = _
  rw [congrArg Prod.snd (first_circle_coordinates 994919424 574790326 157773799 CirclePower994919424)]
  rfl
#print axioms FirstGeometry00Y
end AspisRefine.PinnedArithmetic
