import AspisPinnedFirstGeometry01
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
theorem CirclePower296 : (g^(296:Nat)).val = (224965265,159335170) := by
  exact circle_power_even 148 1797069868 1569931230 224965265 159335170 CirclePower148 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (764776043544224524) 224965265 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5642552216530355280) 159335170 2147483647).mpr (by norm_num))
theorem CirclePower592 : (g^(592:Nat)).val = (462102546,1660293932) := by
  exact circle_power_even 296 224965265 159335170 462102546 1660293932 CirclePower296 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (25221674057591325) 462102546 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (71689757485740100) 1660293932 2147483647).mpr (by norm_num))
theorem CirclePower593 : (g^(593:Nat)).val = (265460478,1351110453) := by
  exact circle_power_odd 592 462102546 1660293932 265460478 1351110453 CirclePower592 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2105272334506952944) 265460478 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (585951495086989222) 1351110453 2147483647).mpr (by norm_num))
theorem CirclePower1186 : (g^(1186:Nat)).val = (1493603768,178644488) := by
  exact circle_power_even 593 265460478 1351110453 1493603768 178644488 CirclePower593 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1755030190825876725) 1493603768 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (717332853368353068) 178644488 2147483647).mpr (by norm_num))
theorem CirclePower2372 : (g^(2372:Nat)).val = (339065237,1399834585) := by
  exact circle_power_even 1186 1493603768 178644488 339065237 1399834585 CirclePower1186 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2198938362691015680) 339065237 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (533648160818461568) 1399834585 2147483647).mpr (by norm_num))
theorem CirclePower2373 : (g^(2373:Nat)).val = (1264728257,1157289740) := by
  exact circle_power_odd 2372 339065237 1399834585 1264728257 1157289740 CirclePower2372 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1775006803346167981) 1264728257 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (429938732083966221) 1157289740 2147483647).mpr (by norm_num))
theorem CirclePower4746 : (g^(4746:Nat)).val = (92065476,1052594527) := by
  exact circle_power_even 2373 1264728257 1157289740 92065476 1052594527 CirclePower2373 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (260218021744990449) 92065476 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2927314071428366360) 1052594527 2147483647).mpr (by norm_num))
theorem CirclePower9492 : (g^(9492:Nat)).val = (976781265,1346543954) := by
  exact circle_power_even 4746 92065476 1052594527 976781265 1346543954 CirclePower4746 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1099479186399247153) 976781265 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (193815232326499704) 1346543954 2147483647).mpr (by norm_num))
theorem CirclePower18984 : (g^(18984:Nat)).val = (1937287884,767426734) := by
  exact circle_power_even 9492 976781265 1346543954 1937287884 767426734 CirclePower9492 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-859078980398953891) 1937287884 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2630557813532443620) 767426734 2147483647).mpr (by norm_num))
theorem CirclePower18985 : (g^(18985:Nat)).val = (1832678870,1948386164) := by
  exact circle_power_odd 18984 1937287884 767426734 1832678870 1948386164 CirclePower18984 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-973106168123700314) 1832678870 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2456503943001506000) 1948386164 2147483647).mpr (by norm_num))
theorem CirclePower37970 : (g^(37970:Nat)).val = (395102279,1822257544) := by
  exact circle_power_even 18985 1832678870 1948386164 395102279 1822257544 CirclePower18985 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-437496803522157996) 395102279 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7141532306726309360) 1822257544 2147483647).mpr (by norm_num))
theorem CirclePower75940 : (g^(75940:Nat)).val = (1633185026,91290250) := by
  exact circle_power_even 37970 395102279 1822257544 1633185026 91290250 CirclePower37970 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3164516745793918095) 1633185026 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1439956217118685552) 91290250 2147483647).mpr (by norm_num))
theorem CirclePower151880 : (g^(151880:Nat)).val = (1537600674,642002558) := by
  exact circle_power_even 75940 1633185026 91290250 1537600674 642002558 CirclePower75940 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2658959419405558176) 1537600674 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (298187738639593000) 642002558 2147483647).mpr (by norm_num))
theorem CirclePower303760 : (g^(303760:Nat)).val = (576435232,1564167895) := by
  exact circle_power_even 151880 1537600674 642002558 576435232 1564167895 CirclePower151880 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1952048548206710912) 576435232 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1974287131781048184) 1564167895 2147483647).mpr (by norm_num))
theorem CirclePower607520 : (g^(607520:Nat)).val = (762051271,278472284) := by
  exact circle_power_even 303760 576435232 1564167895 762051271 278472284 CirclePower303760 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2114343627057837201) 762051271 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1803282966882553280) 278472284 2147483647).mpr (by norm_num))
theorem CirclePower607521 : (g^(607521:Nat)).val = (2085428818,1563542416) := by
  exact circle_power_odd 607520 762051271 278472284 2085428818 1563542416 CirclePower607520 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-353106146965711190) 2085428818 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (966290021917121601) 1563542416 2147483647).mpr (by norm_num))
theorem CirclePower1215042 : (g^(1215042:Nat)).val = (1396823795,928497454) := by
  exact circle_power_even 607521 2085428818 1563542416 1396823795 928497454 CirclePower607521 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1904348468313760068) 1396823795 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6521312824983488576) 928497454 2147483647).mpr (by norm_num))
theorem CirclePower2430084 : (g^(2430084:Nat)).val = (1209097875,1972409409) := by
  exact circle_power_even 1215042 1396823795 928497454 1209097875 1972409409 CirclePower1215042 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1089009192193719909) 1209097875 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2593894674688235860) 1972409409 2147483647).mpr (by norm_num))
theorem CirclePower4860168 : (g^(4860168:Nat)).val = (370387539,1978568081) := by
  exact circle_power_even 2430084 1209097875 1972409409 370387539 1978568081 CirclePower2430084 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2428481205382213656) 370387539 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4769672050103811750) 1978568081 2147483647).mpr (by norm_num))
theorem CirclePower9720336 : (g^(9720336:Nat)).val = (48642293,1692966236) := by
  exact circle_power_even 4860168 370387539 1978568081 48642293 1692966236 CirclePower4860168 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3777544722105546040) 48642293 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1465673924531085318) 1692966236 2147483647).mpr (by norm_num))
theorem CirclePower19440672 : (g^(19440672:Nat)).val = (1911674025,536327366) := by
  exact circle_power_even 9720336 48642293 1692966236 1911674025 536327366 CirclePower9720336 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2863768603567709847) 1911674025 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (164699519381238296) 536327366 2147483647).mpr (by norm_num))
theorem CirclePower38881344 : (g^(38881344:Nat)).val = (1553086431,1512752023) := by
  exact circle_power_even 19440672 1911674025 536327366 1553086431 1512752023 CirclePower19440672 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3366850534339202669) 1553086431 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2050566188957736300) 1512752023 2147483647).mpr (by norm_num))
theorem CirclePower77762688 : (g^(77762688:Nat)).val = (587257650,422780033) := by
  exact circle_power_even 38881344 1553086431 1512752023 587257650 422780033 CirclePower38881344 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (123658779065725232) 587257650 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4698869280778199826) 422780033 2147483647).mpr (by norm_num))
theorem CirclePower155525376 : (g^(155525376:Nat)).val = (1424946920,94378166) := by
  exact circle_power_even 77762688 587257650 422780033 1424946920 94378166 CirclePower77762688 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (166128591180041411) 1424946920 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (496561617293004900) 94378166 2147483647).mpr (by norm_num))
theorem CirclePower311050752 : (g^(311050752:Nat)).val = (2075928800,1267315550) := by
  exact circle_power_even 155525376 1424946920 94378166 2075928800 1267315550 CirclePower155525376 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2021566486599962844) 2075928800 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (268967753913897440) 1267315550 2147483647).mpr (by norm_num))
theorem CirclePower622101504 : (g^(622101504:Nat)).val = (239529550,287440375) := by
  exact circle_power_even 311050752 2075928800 1267315550 239529550 287440375 CirclePower311050752 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2703391679397637500) 239529550 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5261713697865680000) 287440375 2147483647).mpr (by norm_num))
theorem FirstGeometry02X : AspisWide.FinalEncoder.exactCircleX (K := WideExact) ⟨18985,by omega⟩ = (word 239529550 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleX
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(622101504:Int)).val.1) = _
  rw [congrArg Prod.fst (first_circle_coordinates 622101504 239529550 287440375 CirclePower622101504)]
  rfl
#print axioms FirstGeometry02X
theorem FirstGeometry02Y : AspisWide.FinalEncoder.exactCircleY (K := WideExact) ⟨18985,by omega⟩ = (word 287440375 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleY
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(622101504:Int)).val.2) = _
  rw [congrArg Prod.snd (first_circle_coordinates 622101504 239529550 287440375 CirclePower622101504)]
  rfl
#print axioms FirstGeometry02Y
end AspisRefine.PinnedArithmetic
