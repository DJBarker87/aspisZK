import AspisPinnedSecondGeometry21
import AspisPinnedSecondFoldReconstruction
import AspisPinnedTree2LeafGroup03
import AspisPinnedOpeningDigits30
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes
def Second21Leaf : Fin 4 → WideExact := ![(word 1693625897 1347097267 1888800107 1349801670 1393932382 1302115272 587099120 76301875),(word 515456726 2098721592 2050987071 1518773783 99071110 608978271 1650891294 275685014),(word 385959145 1789395018 356265012 1776913040 1202938908 535895787 330886326 1845110923),(word 52412469 270938729 25966741 554955309 1069254273 1436649735 1077473187 1476203056)]
def Second21Coefficients : Fin 4 → WideExact := ![(word 1198734471 302796328 543633821 226369127 1478170080 1507780678 374716570 918325217),(word 106978064 1740493134 1914235413 257823789 1669535690 1164742041 1822612249 1266034042),(word 847405593 1655668919 445475142 737695069 98771969 1592614911 344257611 785317787),(word 278146168 1565882852 1947774612 215517369 619737591 882322569 181734457 707510960)]
theorem Second21Selected : selectedPosition pinnedQueries 2 46968 = some 21 := by rfl
theorem Second21Packed : packed pinnedParsed pinnedQueries 2 46968 = some (slice proofBytes 28199 128) := by
  exact packed_second_selected pinnedParsed pinnedQueries 46968 21 Second21Selected
theorem Second21Decode : FoldedLeafCodec.decodeFolded (slice proofBytes 28199 128) = some Second21Leaf := by
  rw [leaf2_21Payload]
  apply (FoldedLeafCodec.decodeFolded_eq_some_iff _ _).mpr
  refine ⟨by rfl,?_⟩
  intro j
  fin_cases j
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
theorem Second21Fibre : (fun t => (words pinnedParsed pinnedQueries).final
    (AspisR1.childIndex (⟨46968,by omega⟩ : Fin 65536) t)) = Second21Leaf :=
  selected_final_fibre _ _ _ _ _ Second21Packed Second21Decode
theorem Second21X0 : SecondFoldRestoration.x0 (K := WideExact) ⟨46968,by omega⟩ = (word 632657164 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x0
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨187872,by omega⟩) = _
  rw [SecondGeometry21X0]
  rfl
theorem Second21X1 : SecondFoldRestoration.x1 (K := WideExact) ⟨46968,by omega⟩ = (word 1186554367 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x1
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨187874,by omega⟩) = _
  rw [SecondGeometry21X1]
  rfl
theorem Second21X2 : SecondFoldRestoration.x2 (K := WideExact) ⟨46968,by omega⟩ = (word 968222885 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x2
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine17X ⟨93936,by omega⟩) = _
  rw [SecondGeometry21X2]
  rfl
theorem Second21Plus0 : (word 1198734471 302796328 543633821 226369127 1478170080 1507780678 374716570 918325217) + (word 968222885 0 0 0 0 0 0 0) * (word 847405593 1655668919 445475142 737695069 98771969 1592614911 344257611 785317787) = (word 30799488 649167606 1969893589 360545903 746501746 2029288595 1118995207 1249735268) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (820477489218330276) 30799488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1603056537661807643) 649167606 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (431319227726658491) 1969893589 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (714253248183823192) 360545903 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (95633282260480645) 746501746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1542006205330218913) 2029288595 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (333318097680344305) 1118995207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (760362654289280712) 1249735268 2147483647).mpr (by norm_num)
theorem Second21Product0 : (word 0 0 0 0 0 0 0 0) + (word 968222885 0 0 0 0 0 0 0) * (word 847405593 1655668919 445475142 737695069 98771969 1592614911 344257611 785317787) = (word 979548664 346371278 1426259768 134176776 1415815313 521507917 744278637 331410051) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (820477488019595805) 979548664 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1603056537359011315) 346371278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (431319227183024670) 1426259768 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (714253247957454065) 134176776 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (95633280782310565) 1415815313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1542006203822438235) 521507917 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (333318097305627735) 744278637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (760362653370955495) 331410051 2147483647).mpr (by norm_num)
theorem Second21Minus0 : (word 1198734471 302796328 543633821 226369127 1478170080 1507780678 374716570 918325217) - (word 979548664 346371278 1426259768 134176776 1415815313 521507917 744278637 331410051) = (word 219185807 2103908697 1264857700 92192351 62354767 986272761 1777921580 586915166) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-43574950) 2103908697 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-882625947) 1264857700 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-369562067) 1777921580 2147483647).mpr (by norm_num)
theorem Second21Plus1 : (word 106978064 1740493134 1914235413 257823789 1669535690 1164742041 1822612249 1266034042) + (word 968222885 0 0 0 0 0 0 0) * (word 278146168 1565882852 1947774612 215517369 619737591 882322569 181734457 707510960) = (word 780095454 580171276 993233697 1953335766 1024390626 1087076630 1429645371 193825828) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (269307485339632744) 780095454 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1516123614275961154) 580171276 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1885879956074631033) 993233697 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (208668849038613354) 1953335766 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (600044119970505725) 1024390626 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (854284904422533606) 1087076630 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (175959462083060694) 1429645371 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (685028304126353642) 193825828 2147483647).mpr (by norm_num)
theorem Second21Product1 : (word 0 0 0 0 0 0 0 0) + (word 968222885 0 0 0 0 0 0 0) * (word 278146168 1565882852 1947774612 215517369 619737591 882322569 181734457 707510960) = (word 673117390 987161789 1226481931 1695511977 1502338583 2069818236 1754516769 1075275433) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (269307485232654680) 673117390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1516123612535468020) 987161789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1885879954160395620) 1226481931 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (208668848780789565) 1695511977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (600044118300970035) 1502338583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (854284903257791565) 2069818236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (175959460260448445) 1754516769 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (685028302860319600) 1075275433 2147483647).mpr (by norm_num)
theorem Second21Minus1 : (word 106978064 1740493134 1914235413 257823789 1669535690 1164742041 1822612249 1266034042) - (word 673117390 987161789 1226481931 1695511977 1502338583 2069818236 1754516769 1075275433) = (word 1581344321 753331345 687753482 709795459 167197107 1242407452 68095480 190758609) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-566139326) 1581344321 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1437688188) 709795459 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-905076195) 1242407452 2147483647).mpr (by norm_num)
theorem Second21Evaluation0 : (word 30799488 649167606 1969893589 360545903 746501746 2029288595 1118995207 1249735268) + (word 632657164 0 0 0 0 0 0 0) * (word 780095454 580171276 993233697 1953335766 1024390626 1087076630 1429645371 193825828) = (word 1693625897 1347097267 1888800107 1349801670 1393932382 1302115272 587099120 76301875) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (493532977607731944) 1693625897 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (367049514757588870) 1347097267 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (628376415903148897) 1888800107 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1235791866417873527) 1349801670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (648088069019846410) 1393932382 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (687746819815765915) 1302115272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (904475387061583051) 587099120 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (122625299902167060) 76301875 2147483647).mpr (by norm_num)
theorem Second21EvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 632657164 0 0 0 0 0 0 0) * (word 780095454 580171276 993233697 1953335766 1024390626 1087076630 1429645371 193825828) = (word 1662826409 697929661 2066390165 989255767 647430636 1420310324 1615587560 974050254) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (493532977576932456) 1662826409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (367049514108421264) 697929661 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (628376413933255308) 2066390165 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1235791866057327624) 989255767 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (648088068273344664) 647430636 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (687746817786477320) 1420310324 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (904475385942587844) 1615587560 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (122625298652431792) 974050254 2147483647).mpr (by norm_num)
theorem Second21Evaluation1 : (word 30799488 649167606 1969893589 360545903 746501746 2029288595 1118995207 1249735268) - (word 1662826409 697929661 2066390165 989255767 647430636 1420310324 1615587560 974050254) = (word 515456726 2098721592 2050987071 1518773783 99071110 608978271 1650891294 275685014) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1632026921) 515456726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-48762055) 2098721592 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-96496576) 2050987071 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-628709864) 1518773783 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-496592353) 1650891294 2147483647).mpr (by norm_num)
theorem Second21Evaluation2 : (word 219185807 2103908697 1264857700 92192351 62354767 986272761 1777921580 586915166) + (word 1186554367 0 0 0 0 0 0 0) * (word 1581344321 753331345 687753482 709795459 167197107 1242407452 68095480 190758609) = (word 385959145 1789395018 356265012 1776913040 1202938908 535895787 330886326 1845110923) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1876351010032385614) 385959145 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (893868599311642312) 1789395018 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (816056898751413594) 356265012 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (842210901645411804) 1776913040 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (198388457522971036) 1202938908 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1474183988750215645) 535895787 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (80798990944882740) 330886326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (226345461138710669) 1845110923 2147483647).mpr (by norm_num)
theorem Second21EvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 1186554367 0 0 0 0 0 0 0) * (word 1581344321 753331345 687753482 709795459 167197107 1242407452 68095480 190758609) = (word 166773338 1832969968 1238890959 1684720689 1140584141 1697106673 700448393 1258195757) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1876351009813199807) 166773338 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (893868597207733615) 1832969968 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (816056897486555894) 1238890959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (842210901553219453) 1684720689 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (198388457460616269) 1140584141 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1474183987763942884) 1697106673 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (80798989166961160) 700448393 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (226345460551795503) 1258195757 2147483647).mpr (by norm_num)
theorem Second21Evaluation3 : (word 219185807 2103908697 1264857700 92192351 62354767 986272761 1777921580 586915166) - (word 166773338 1832969968 1238890959 1684720689 1140584141 1697106673 700448393 1258195757) = (word 52412469 270938729 25966741 554955309 1069254273 1436649735 1077473187 1476203056) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1592528338) 554955309 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1078229374) 1069254273 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-710833912) 1436649735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-671280591) 1476203056 2147483647).mpr (by norm_num)
theorem Second21Evaluation : AspisV5FriConcreteEncoderCommutation.radix4Evaluate
    (SecondFoldRestoration.x0 ⟨46968,by omega⟩) (SecondFoldRestoration.x1 ⟨46968,by omega⟩)
    (SecondFoldRestoration.x2 ⟨46968,by omega⟩) Second21Coefficients = Second21Leaf := by
  rw [Second21X0,Second21X1,Second21X2]
  unfold Second21Coefficients
  rw [radix4_evaluate_normalized]
  rw [Second21Plus0,Second21Plus1]
  have p0 : (word 968222885 0 0 0 0 0 0 0) * (word 847405593 1655668919 445475142 737695069 98771969 1592614911 344257611 785317787) = (word 979548664 346371278 1426259768 134176776 1415815313 521507917 744278637 331410051) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second21Product0
  have p1 : (word 968222885 0 0 0 0 0 0 0) * (word 278146168 1565882852 1947774612 215517369 619737591 882322569 181734457 707510960) = (word 673117390 987161789 1226481931 1695511977 1502338583 2069818236 1754516769 1075275433) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second21Product1
  rw [p0,p1,Second21Minus0,Second21Minus1]
  have ep1 : (word 632657164 0 0 0 0 0 0 0) * (word 780095454 580171276 993233697 1953335766 1024390626 1087076630 1429645371 193825828) = (word 1662826409 697929661 2066390165 989255767 647430636 1420310324 1615587560 974050254) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second21EvalProduct1
  have ep3 : (word 1186554367 0 0 0 0 0 0 0) * (word 1581344321 753331345 687753482 709795459 167197107 1242407452 68095480 190758609) = (word 166773338 1832969968 1238890959 1684720689 1140584141 1697106673 700448393 1258195757) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second21EvalProduct3
  rw [Second21Evaluation0,Second21Evaluation2,ep1,ep3,Second21Evaluation1,Second21Evaluation3]
  rfl
theorem Second21HornerCell3 : (word 278146168 1565882852 1947774612 215517369 619737591 882322569 181734457 707510960) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 0 0 0 0 0 0 0 0) = (word 278146168 1565882852 1947774612 215517369 619737591 882322569 181734457 707510960) := by
  rw [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,mul_zero,add_zero]
theorem Second21HornerCell2 : (word 847405593 1655668919 445475142 737695069 98771969 1592614911 344257611 785317787) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 278146168 1565882852 1947774612 215517369 619737591 882322569 181734457 707510960) = (word 441425310 940695440 1801070905 355317258 1720286317 1298144739 1808802444 1574009248) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6066634926454626747) 441425310 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14067732295853055891) 940695440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2074939695540633972) 1801070905 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5980436134104147988) 355317258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1165953850458892767) 1720286317 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15769702357353210980) 1298144739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1616512382120614542) 1808802444 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8731471933917930162) 1574009248 2147483647).mpr (by norm_num)
theorem Second21HornerCell1 : (word 106978064 1740493134 1914235413 257823789 1669535690 1164742041 1822612249 1266034042) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 441425310 940695440 1801070905 355317258 1720286317 1298144739 1808802444 1574009248) = (word 461801313 2101416147 1764559835 905936528 2064319259 315243401 465055645 1296286088) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9452532483823054896) 461801313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25379875939020845929) 2101416147 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3942278158738743793) 1764559835 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18261155698868366806) 905936528 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-687662647975270866) 2064319259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20765666357086604405) 315243401 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2925230792659905484) 465055645 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11398396892340897372) 1296286088 2147483647).mpr (by norm_num)
theorem Second21HornerCell0 : (word 1198734471 302796328 543633821 226369127 1478170080 1507780678 374716570 918325217) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 461801313 2101416147 1764559835 905936528 2064319259 315243401 465055645 1296286088) = (word 1040057053 385749726 529247356 1350300937 1342666760 1606872357 1401204602 752424604) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4482559996799187967) 1040057053 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23568086448672915286) 385749726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4026885908257019063) 529247356 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11811144664540035594) 1350300937 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4429747289795676309) 1342666760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16751854059451963420) 1606872357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1444680267332730476) 1401204602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12528398012992288607) 752424604 2147483647).mpr (by norm_num)
def Second21Value : WideExact := (word 1040057053 385749726 529247356 1350300937 1342666760 1606872357 1401204602 752424604)
attribute [local irreducible] horner word
def Second21Tail4 : List WideExact := []
theorem Second21Horner4 : horner Opening1Point Second21Tail4 = (word 0 0 0 0 0 0 0 0) := by rw [Second21Tail4,horner,word]; rfl
def Second21Tail3 : List WideExact := (word 278146168 1565882852 1947774612 215517369 619737591 882322569 181734457 707510960) :: Second21Tail4
theorem Second21Horner3 : horner Opening1Point Second21Tail3 = (word 278146168 1565882852 1947774612 215517369 619737591 882322569 181734457 707510960) := by
  rw [Second21Tail3]
  exact horner_step _ _ _ _ _ Second21Horner4 Second21HornerCell3
def Second21Tail2 : List WideExact := (word 847405593 1655668919 445475142 737695069 98771969 1592614911 344257611 785317787) :: Second21Tail3
theorem Second21Horner2 : horner Opening1Point Second21Tail2 = (word 441425310 940695440 1801070905 355317258 1720286317 1298144739 1808802444 1574009248) := by
  rw [Second21Tail2]
  exact horner_step _ _ _ _ _ Second21Horner3 Second21HornerCell2
def Second21Tail1 : List WideExact := (word 106978064 1740493134 1914235413 257823789 1669535690 1164742041 1822612249 1266034042) :: Second21Tail2
theorem Second21Horner1 : horner Opening1Point Second21Tail1 = (word 461801313 2101416147 1764559835 905936528 2064319259 315243401 465055645 1296286088) := by
  rw [Second21Tail1]
  exact horner_step _ _ _ _ _ Second21Horner2 Second21HornerCell1
def Second21Tail0 : List WideExact := (word 1198734471 302796328 543633821 226369127 1478170080 1507780678 374716570 918325217) :: Second21Tail1
theorem Second21Horner0 : horner Opening1Point Second21Tail0 = (word 1040057053 385749726 529247356 1350300937 1342666760 1606872357 1401204602 752424604) := by
  rw [Second21Tail0]
  exact horner_step _ _ _ _ _ Second21Horner1 Second21HornerCell0
theorem Second21Spine : List.ofFn Second21Coefficients = Second21Tail0 := by rfl
theorem Second21Horner : horner Opening1Point (List.ofFn Second21Coefficients) = Second21Value := by
  rw [Second21Spine,Second21Horner0,Second21Value]
attribute [local irreducible] words
theorem Second21Actual : AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point
    (AspisR1.parentIndex (pinnedQueries ⟨21,by omega⟩)) = Second21Value := by
  have hc := second_channels (words pinnedParsed pinnedQueries).final
    (⟨46968,by omega⟩ : Fin 65536) Second21Coefficients
    (Second21Fibre.trans Second21Evaluation.symm)
  change AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point ⟨46968,by omega⟩ = _
  rw [second_curve_horner _ _ _ _ hc,Second21Horner]
#print axioms Second21Selected
#print axioms Second21Packed
#print axioms Second21Decode
#print axioms Second21Fibre
#print axioms Second21X0
#print axioms Second21X1
#print axioms Second21X2
#print axioms Second21Evaluation
#print axioms Second21Horner
#print axioms Second21Actual
end AspisRefine.PinnedArithmetic
