import AspisPinnedFirstGeometry10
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
theorem CirclePower79 : (g^(79:Nat)).val = (1868709812,514083020) := by
  exact circle_power_odd 78 781174115 499310652 1868709812 514083020 CirclePower78 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-633131808523490366) 1868709812 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (990538014640182949) 514083020 2147483647).mpr (by norm_num))
theorem CirclePower158 : (g^(158:Nat)).val = (489525484,1281277745) := by
  exact circle_power_even 79 1868709812 514083020 489525484 1281277745 CirclePower79 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3227795010012754944) 489525484 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1921343967313184480) 1281277745 2147483647).mpr (by norm_num))
theorem CirclePower159 : (g^(159:Nat)).val = (1821188515,935469127) := by
  exact circle_power_odd 158 489525484 1281277745 1821188515 935469127 CirclePower158 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1624675328227728167) 1821188515 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (620724103934352822) 935469127 2147483647).mpr (by norm_num))
theorem CirclePower318 : (g^(318:Nat)).val = (1813013584,1649406943) := by
  exact circle_power_even 159 1821188515 935469127 1813013584 1649406943 CirclePower159 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2441625119597763096) 1813013584 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3407331260458952810) 1649406943 2147483647).mpr (by norm_num))
theorem CirclePower636 : (g^(636:Nat)).val = (420776129,845069566) := by
  exact circle_power_even 318 1813013584 1649406943 420776129 845069566 CirclePower318 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (566474992151919807) 420776129 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5980794386405827424) 845069566 2147483647).mpr (by norm_num))
theorem CirclePower1272 : (g^(1272:Nat)).val = (1010783342,1393820171) := by
  exact circle_power_even 636 420776129 845069566 1010783342 1393820171 CirclePower636 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-537090020643203715) 1010783342 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (711170201434380028) 1393820171 2147483647).mpr (by norm_num))
theorem CirclePower1273 : (g^(1273:Nat)).val = (582924677,1800608290) := by
  exact circle_power_odd 1272 1010783342 1393820171 582924677 1800608290 CirclePower1272 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1767380453942315049) 582924677 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1281685230935092808) 1800608290 2147483647).mpr (by norm_num))
theorem CirclePower2546 : (g^(2546:Nat)).val = (177724334,752502535) := by
  exact circle_power_even 1273 582924677 1800608290 177724334 752502535 CirclePower1273 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2902389034961169771) 177724334 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2099238011703544660) 752502535 2147483647).mpr (by norm_num))
theorem CirclePower2547 : (g^(2547:Nat)).val = (1552779500,145264177) := by
  exact circle_power_odd 2546 177724334 752502535 1552779500 145264177 CirclePower2546 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-954182110862022637) 1552779500 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (225356558251805952) 145264177 2147483647).mpr (by norm_num))
theorem CirclePower5094 : (g^(5094:Nat)).val = (4150727,1952033949) := by
  exact circle_power_even 2547 1552779500 145264177 4150727 1952033949 CirclePower2547 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2390022494500762671) 4150727 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (451126472259943000) 1952033949 2147483647).mpr (by norm_num))
theorem CirclePower10188 : (g^(10188:Nat)).val = (694140942,1707328076) := by
  exact circle_power_even 5094 4150727 1952033949 694140942 1707328076 CirclePower5094 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3810419309513906072) 694140942 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (16204720034061846) 1707328076 2147483647).mpr (by norm_num))
theorem CirclePower10189 : (g^(10189:Nat)).val = (1472827348,702963021) := by
  exact circle_power_odd 10188 694140942 1707328076 1472827348 702963021 CirclePower10188 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2164912184719560664) 1472827348 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (880178924699013418) 702963021 2147483647).mpr (by norm_num))
theorem CirclePower20378 : (g^(20378:Nat)).val = (2144831732,1412016643) := by
  exact circle_power_even 10189 1472827348 702963021 2144831732 1412016643 CirclePower10189 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1675063388123266663) 2144831732 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2070686323922996616) 1412016643 2147483647).mpr (by norm_num))
theorem CirclePower20379 : (g^(20379:Nat)).val = (763097568,1993933661) := by
  exact circle_power_odd 20378 2144831732 1412016643 763097568 1993933661 CirclePower20378 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1790453793307106725) 763097568 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2719671997345600722) 1993933661 2147483647).mpr (by norm_num))
theorem CirclePower40758 : (g^(40758:Nat)).val = (1138902059,1441774937) := by
  exact circle_power_even 20379 763097568 1993933661 1138902059 1441774937 CirclePower20379 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3393453546181348297) 1138902059 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3043131854924872896) 1441774937 2147483647).mpr (by norm_num))
theorem CirclePower40759 : (g^(40759:Nat)).val = (1227545601,678767942) := by
  exact circle_power_odd 40758 1138902059 1441774937 1227545601 678767942 CirclePower40758 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1828187663943276033) 1227545601 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1444141278934593431) 678767942 2147483647).mpr (by norm_num))
theorem CirclePower81518 : (g^(81518:Nat)).val = (1383158423,737372713) := by
  exact circle_power_even 40759 1227545601 678767942 1383158423 737372713 CirclePower40759 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1046142283447535837) 1383158423 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1666437202603846284) 737372713 2147483647).mpr (by norm_num))
theorem CirclePower81519 : (g^(81519:Nat)).val = (723471985,1702224395) := by
  exact circle_power_odd 81518 1383158423 737372713 723471985 1702224395 CirclePower81518 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-934997315275268953) 723471985 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1753861234920780555) 1702224395 2147483647).mpr (by norm_num))
theorem CirclePower163038 : (g^(163038:Nat)).val = (937180281,483858186) := by
  exact circle_power_even 81519 723471985 1702224395 937180281 483858186 CirclePower81519 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2374156177853275800) 937180281 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2463023323932148150) 483858186 2147483647).mpr (by norm_num))
theorem CirclePower326076 : (g^(326076:Nat)).val = (692281393,343707104) := by
  exact circle_power_even 163038 937180281 483858186 692281393 343707104 CirclePower163038 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (644188134936028365) 692281393 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (906924701439260532) 343707104 2147483647).mpr (by norm_num))
theorem CirclePower652152 : (g^(652152:Nat)).val = (2049977581,1384885202) := by
  exact circle_power_even 326076 692281393 343707104 2049977581 1384885202 CirclePower326076 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (361118953753953633) 2049977581 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (475884065482231744) 1384885202 2147483647).mpr (by norm_num))
theorem CirclePower652153 : (g^(652153:Nat)).val = (2011249276,1655324567) := by
  exact circle_power_odd 652152 2049977581 1384885202 2011249276 1655324567 CirclePower652152 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1756050805533788084) 2011249276 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2599395812362710567) 1655324567 2147483647).mpr (by norm_num))
theorem CirclePower1304306 : (g^(1304306:Nat)).val = (657818173,469486903) := by
  exact circle_power_even 652153 2011249276 1655324567 657818173 469486903 CirclePower652153 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1305024228096786687) 657818173 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6658540673847526984) 469486903 2147483647).mpr (by norm_num))
theorem CirclePower2608612 : (g^(2608612:Nat)).val = (588081288,1582726843) := by
  exact circle_power_even 1304306 657818173 469486903 588081288 1582726843 CirclePower1304306 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (212306796640526520) 588081288 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (617674033557776438) 1582726843 2147483647).mpr (by norm_num))
theorem CirclePower5217224 : (g^(5217224:Nat)).val = (70270371,931637157) := by
  exact circle_power_even 2608612 588081288 1582726843 70270371 931637157 CirclePower2608612 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2159184658257007705) 70270371 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1861544080767227568) 931637157 2147483647).mpr (by norm_num))
theorem CirclePower10434448 : (g^(10434448:Nat)).val = (137648034,1713796048) := by
  exact circle_power_even 5217224 70270371 931637157 137648034 1713796048 CirclePower5217224 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-863009867262565008) 137648034 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (130932977319550494) 1713796048 2147483647).mpr (by norm_num))
theorem CirclePower20868896 : (g^(20868896:Nat)).val = (816596414,83512535) := by
  exact circle_power_even 10434448 137648034 1713796048 816596414 83512535 CirclePower10434448 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2918149912876353148) 816596414 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (471801313368339264) 83512535 2147483647).mpr (by norm_num))
theorem CirclePower41737792 : (g^(41737792:Nat)).val = (967060059,900142304) := by
  exact circle_power_even 20868896 816596414 83512535 967060059 900142304 CirclePower20868896 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (659855359855533171) 967060059 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (136392073210098980) 900142304 2147483647).mpr (by norm_num))
theorem CirclePower83475584 : (g^(83475584:Nat)).val = (1461586236,653575551) := by
  exact circle_power_even 41737792 967060059 900142304 1461586236 653575551 CirclePower41737792 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (124948990262655065) 1461586236 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1740983339229271872) 653575551 2147483647).mpr (by norm_num))
theorem CirclePower166951168 : (g^(166951168:Nat)).val = (1533035347,1231717980) := by
  exact circle_power_even 83475584 1461586236 653575551 1533035347 1231717980 CirclePower83475584 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1709073324399694095) 1533035347 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1910514059055432072) 1231717980 2147483647).mpr (by norm_num))
theorem CirclePower333902336 : (g^(333902336:Nat)).val = (643787280,1933126583) := by
  exact circle_power_even 166951168 1533035347 1231717980 643787280 1933126583 CirclePower166951168 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (833068192896130009) 643787280 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3776534401750878120) 1933126583 2147483647).mpr (by norm_num))
theorem CirclePower667804672 : (g^(667804672:Nat)).val = (1587830321,1245756581) := by
  exact circle_power_even 333902336 643787280 1933126583 1587830321 1245756581 CirclePower333902336 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3322516324011457489) 1587830321 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2489044609530528480) 1245756581 2147483647).mpr (by norm_num))
theorem FirstGeometry11X : AspisWide.FinalEncoder.exactCircleX (K := WideExact) ⟨126201,by omega⟩ = (word 1587830321 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleX
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(667804672:Int)).val.1) = _
  rw [congrArg Prod.fst (first_circle_coordinates 667804672 1587830321 1245756581 CirclePower667804672)]
  rfl
#print axioms FirstGeometry11X
theorem FirstGeometry11Y : AspisWide.FinalEncoder.exactCircleY (K := WideExact) ⟨126201,by omega⟩ = (word 1245756581 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleY
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(667804672:Int)).val.2) = _
  rw [congrArg Prod.snd (first_circle_coordinates 667804672 1587830321 1245756581 CirclePower667804672)]
  rfl
#print axioms FirstGeometry11Y
end AspisRefine.PinnedArithmetic
