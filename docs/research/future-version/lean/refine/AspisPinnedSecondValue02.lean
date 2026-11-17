import AspisPinnedSecondGeometry02
import AspisPinnedSecondFoldReconstruction
import AspisPinnedTree2LeafGroup00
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
def Second02Leaf : Fin 4 → WideExact := ![(word 1786440179 111295007 427615926 1633246646 1934324155 316977863 458491637 203738203),(word 822494792 982000937 1834553996 776282123 1668400313 626251044 813316328 1434431606),(word 2050947684 1562264675 1630649838 934168570 1991903931 1795193326 594962957 1137396929),(word 2035178034 5482909 563037703 772655330 1227744718 1413208145 1556228171 2029518983)]
def Second02Coefficients : Fin 4 → WideExact := ![(word 63152437 665260882 577093454 1565959079 94980544 2111649418 1392620685 1738142342),(word 644320605 823179302 594217031 1505356994 201934520 1789142048 1313130210 839354771),(word 849516417 316448451 377788256 1032185469 2002265279 422158467 632654250 342420065),(word 1861048650 771155206 124825147 1496732667 276145760 320317886 1508727655 98143684)]
theorem Second02Selected : selectedPosition pinnedQueries 2 4746 = some 2 := by rfl
theorem Second02Packed : packed pinnedParsed pinnedQueries 2 4746 = some (slice proofBytes 12391 128) := by
  exact packed_second_selected pinnedParsed pinnedQueries 4746 2 Second02Selected
theorem Second02Decode : FoldedLeafCodec.decodeFolded (slice proofBytes 12391 128) = some Second02Leaf := by
  rw [leaf2_2Payload]
  apply (FoldedLeafCodec.decodeFolded_eq_some_iff _ _).mpr
  refine ⟨by rfl,?_⟩
  intro j
  fin_cases j
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
theorem Second02Fibre : (fun t => (words pinnedParsed pinnedQueries).final
    (AspisR1.childIndex (⟨4746,by omega⟩ : Fin 65536) t)) = Second02Leaf :=
  selected_final_fibre _ _ _ _ _ Second02Packed Second02Decode
theorem Second02X0 : SecondFoldRestoration.x0 (K := WideExact) ⟨4746,by omega⟩ = (word 198601114 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x0
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨18984,by omega⟩) = _
  rw [SecondGeometry02X0]
  rfl
theorem Second02X1 : SecondFoldRestoration.x1 (K := WideExact) ⟨4746,by omega⟩ = (word 1881902324 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x1
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨18986,by omega⟩) = _
  rw [SecondGeometry02X1]
  rfl
theorem Second02X2 : SecondFoldRestoration.x2 (K := WideExact) ⟨4746,by omega⟩ = (word 1816126438 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x2
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine17X ⟨9492,by omega⟩) = _
  rw [SecondGeometry02X2]
  rfl
theorem Second02Plus0 : (word 63152437 665260882 577093454 1565959079 94980544 2111649418 1392620685 1738142342) + (word 1816126438 0 0 0 0 0 0 0) * (word 849516417 316448451 377788256 1032185469 2002265279 422158467 632654250 342420065) = (word 230725662 546647972 1131084961 131022561 1801362234 1545356277 1709645806 1892826728) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1542829224491885083) 230725662 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (574710398790508420) 546647972 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (686111240264605582) 1131084961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1874579320736288501) 131022561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3636366909176326746) 1801362234 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (766693155055899964) 1545356277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1148980110930682185) 1709645806 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (621878134686320812) 1892826728 2147483647).mpr (by norm_num)
theorem Second02Product0 : (word 0 0 0 0 0 0 0 0) + (word 1816126438 0 0 0 0 0 0 0) * (word 849516417 316448451 377788256 1032185469 2002265279 422158467 632654250 342420065) = (word 167573225 2028870737 553991507 712547129 1706381690 1581190506 317025121 154684386) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1542829224428732646) 167573225 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (574710398125247538) 2028870737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (686111239687512128) 553991507 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1874579319170329422) 712547129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3636366909081346202) 1706381690 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (766693152944250546) 1581190506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1148980109538061500) 317025121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (621878132948178470) 154684386 2147483647).mpr (by norm_num)
theorem Second02Minus0 : (word 63152437 665260882 577093454 1565959079 94980544 2111649418 1392620685 1738142342) - (word 167573225 2028870737 553991507 712547129 1706381690 1581190506 317025121 154684386) = (word 2043062859 783873792 23101947 853411950 536082501 530458912 1075595564 1583457956) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-104420788) 2043062859 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1363609855) 783873792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1611401146) 536082501 2147483647).mpr (by norm_num)
theorem Second02Plus1 : (word 644320605 823179302 594217031 1505356994 201934520 1789142048 1313130210 839354771) + (word 1816126438 0 0 0 0 0 0 0) * (word 1861048650 771155206 124825147 1496732667 276145760 320317886 1508727655 98143684) = (word 1423443330 1968181282 133540864 121130933 667901071 189898161 1341612667 1952460486) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3379899656313529305) 1423443330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1400515358241115530) 1968181282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (226698250188153417) 133540864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2718255768662307140) 121130933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (501515615679537400) 667901071 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (581737783118012116) 189898161 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2740040183300373100) 1341612667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (178241340074472363) 1952460486 2147483647).mpr (by norm_num)
theorem Second02Product1 : (word 0 0 0 0 0 0 0 0) + (word 1816126438 0 0 0 0 0 0 0) * (word 1861048650 771155206 124825147 1496732667 276145760 320317886 1508727655 98143684) = (word 779122725 1145001980 1686807480 763257586 465966551 548239760 28482457 1113105715) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3379899655669208700) 779122725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1400515357417936228) 1145001980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (226698249593936386) 1686807480 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2718255767156950146) 763257586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (501515615477602880) 465966551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (581737781328870068) 548239760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2740040181987242890) 28482457 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (178241339235117592) 1113105715 2147483647).mpr (by norm_num)
theorem Second02Minus1 : (word 644320605 823179302 594217031 1505356994 201934520 1789142048 1313130210 839354771) - (word 779122725 1145001980 1686807480 763257586 465966551 548239760 28482457 1113105715) = (word 2012681527 1825660969 1054893198 742099408 1883451616 1240902288 1284647753 1873732703) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-134802120) 2012681527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-321822678) 1825660969 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1092590449) 1054893198 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-264032031) 1883451616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-273750944) 1873732703 2147483647).mpr (by norm_num)
theorem Second02Evaluation0 : (word 230725662 546647972 1131084961 131022561 1801362234 1545356277 1709645806 1892826728) + (word 198601114 0 0 0 0 0 0 0) * (word 1423443330 1968181282 133540864 121130933 667901071 189898161 1341612667 1952460486) = (word 1786440179 111295007 427615926 1633246646 1934324155 316977863 458491637 203738203) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (282697431284595282) 1786440179 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (390882995705796120) 111295007 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26521365486007457) 427615926 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24056738364681923) 1633246646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (132645898543755328) 1934324155 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (37713987866507631) 316977863 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (266445771932356844) 458491637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (387760829453408132) 203738203 2147483647).mpr (by norm_num)
theorem Second02EvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 198601114 0 0 0 0 0 0 0) * (word 1423443330 1968181282 133540864 121130933 667901071 189898161 1341612667 1952460486) = (word 1555714517 1712130682 1444014612 1502224085 132961921 919105233 896329478 458395122) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (282697431053869620) 1555714517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (390882995159148148) 1712130682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26521364354922496) 1444014612 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24056738233659362) 1502224085 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (132645896742393094) 132961921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (37713986321151354) 919105233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (266445770222711038) 896329478 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (387760827560581404) 458395122 2147483647).mpr (by norm_num)
theorem Second02Evaluation1 : (word 230725662 546647972 1131084961 131022561 1801362234 1545356277 1709645806 1892826728) - (word 1555714517 1712130682 1444014612 1502224085 132961921 919105233 896329478 458395122) = (word 822494792 982000937 1834553996 776282123 1668400313 626251044 813316328 1434431606) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1324988855) 822494792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1165482710) 982000937 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-312929651) 1834553996 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1371201524) 776282123 2147483647).mpr (by norm_num)
theorem Second02Evaluation2 : (word 2043062859 783873792 23101947 853411950 536082501 530458912 1075595564 1583457956) + (word 1881902324 0 0 0 0 0 0 0) * (word 2012681527 1825660969 1054893198 742099408 1883451616 1240902288 1284647753 1873732703) = (word 2050947684 1562264675 1630649838 934168570 1991903931 1795193326 594962957 1137396929) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3787670045176231607) 2050947684 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3435715621181065748) 1562264675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1985205960911094099) 1630649838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1396558601407636142) 934168570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3544471973828038085) 1991903931 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2335256900174576224) 1795193326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2417581592967673536) 594962957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3526181929913959728) 1137396929 2147483647).mpr (by norm_num)
theorem Second02EvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 1881902324 0 0 0 0 0 0 0) * (word 2012681527 1825660969 1054893198 742099408 1883451616 1240902288 1284647753 1873732703) = (word 7884825 778390883 1607547891 80756620 1455821430 1264734414 1666851040 1701422620) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3787670043133168748) 7884825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3435715620397191956) 778390883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1985205960887992152) 1607547891 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1396558600554224192) 80756620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3544471973291955584) 1455821430 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2335256899644117312) 1264734414 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2417581591892077972) 1666851040 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3526181928330501772) 1701422620 2147483647).mpr (by norm_num)
theorem Second02Evaluation3 : (word 2043062859 783873792 23101947 853411950 536082501 530458912 1075595564 1583457956) - (word 7884825 778390883 1607547891 80756620 1455821430 1264734414 1666851040 1701422620) = (word 2035178034 5482909 563037703 772655330 1227744718 1413208145 1556228171 2029518983) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1584445944) 563037703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-919738929) 1227744718 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-734275502) 1413208145 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-591255476) 1556228171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-117964664) 2029518983 2147483647).mpr (by norm_num)
theorem Second02Evaluation : AspisV5FriConcreteEncoderCommutation.radix4Evaluate
    (SecondFoldRestoration.x0 ⟨4746,by omega⟩) (SecondFoldRestoration.x1 ⟨4746,by omega⟩)
    (SecondFoldRestoration.x2 ⟨4746,by omega⟩) Second02Coefficients = Second02Leaf := by
  rw [Second02X0,Second02X1,Second02X2]
  unfold Second02Coefficients
  rw [radix4_evaluate_normalized]
  rw [Second02Plus0,Second02Plus1]
  have p0 : (word 1816126438 0 0 0 0 0 0 0) * (word 849516417 316448451 377788256 1032185469 2002265279 422158467 632654250 342420065) = (word 167573225 2028870737 553991507 712547129 1706381690 1581190506 317025121 154684386) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second02Product0
  have p1 : (word 1816126438 0 0 0 0 0 0 0) * (word 1861048650 771155206 124825147 1496732667 276145760 320317886 1508727655 98143684) = (word 779122725 1145001980 1686807480 763257586 465966551 548239760 28482457 1113105715) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second02Product1
  rw [p0,p1,Second02Minus0,Second02Minus1]
  have ep1 : (word 198601114 0 0 0 0 0 0 0) * (word 1423443330 1968181282 133540864 121130933 667901071 189898161 1341612667 1952460486) = (word 1555714517 1712130682 1444014612 1502224085 132961921 919105233 896329478 458395122) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second02EvalProduct1
  have ep3 : (word 1881902324 0 0 0 0 0 0 0) * (word 2012681527 1825660969 1054893198 742099408 1883451616 1240902288 1284647753 1873732703) = (word 7884825 778390883 1607547891 80756620 1455821430 1264734414 1666851040 1701422620) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second02EvalProduct3
  rw [Second02Evaluation0,Second02Evaluation2,ep1,ep3,Second02Evaluation1,Second02Evaluation3]
  rfl
theorem Second02HornerCell3 : (word 1861048650 771155206 124825147 1496732667 276145760 320317886 1508727655 98143684) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 0 0 0 0 0 0 0 0) = (word 1861048650 771155206 124825147 1496732667 276145760 320317886 1508727655 98143684) := by
  rw [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,mul_zero,add_zero]
theorem Second02HornerCell2 : (word 849516417 316448451 377788256 1032185469 2002265279 422158467 632654250 342420065) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1861048650 771155206 124825147 1496732667 276145760 320317886 1508727655 98143684) = (word 164672972 1363589636 1131365794 1628861185 1486968387 409270719 1128572477 819588194) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1960899180125897567) 164672972 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10449113780750208708) 1363589636 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1859627432484655882) 1131365794 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14689804430859902053) 1628861185 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6966953316118920057) 1486968387 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10808595689683372214) 409270719 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2520363347712435204) 1128572477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7507666830039236088) 819588194 2147483647).mpr (by norm_num)
theorem Second02HornerCell1 : (word 644320605 823179302 594217031 1505356994 201934520 1789142048 1313130210 839354771) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 164672972 1363589636 1131365794 1628861185 1486968387 409270719 1128572477 819588194) = (word 759473500 1097619319 619073883 440294655 1755390627 599726007 2117493278 1797474283) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6646895392786895449) 759473500 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19776446937356844040) 1097619319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1866838002216009753) 619073883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14592973601754123427) 440294655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8234999315849653468) 1755390627 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14758002149612924461) 599726007 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1073737129130738027) 2117493278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9154977169133879668) 1797474283 2147483647).mpr (by norm_num)
theorem Second02HornerCell0 : (word 63152437 665260882 577093454 1565959079 94980544 2111649418 1392620685 1738142342) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 759473500 1097619319 619073883 440294655 1755390627 599726007 2117493278 1797474283) = (word 462680340 1570271038 660158978 457191543 940602843 952627933 628761115 2013234363) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6376396830341662886) 462680340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22971360214620772969) 1570271038 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6027901644163249349) 660158978 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20098610103419599269) 457191543 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3022191252021810247) 940602843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14303151472715100643) 952627933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3339925480085555468) 628761115 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10803773804520806056) 2013234363 2147483647).mpr (by norm_num)
def Second02Value : WideExact := (word 462680340 1570271038 660158978 457191543 940602843 952627933 628761115 2013234363)
attribute [local irreducible] horner word
def Second02Tail4 : List WideExact := []
theorem Second02Horner4 : horner Opening1Point Second02Tail4 = (word 0 0 0 0 0 0 0 0) := by rw [Second02Tail4,horner,word]; rfl
def Second02Tail3 : List WideExact := (word 1861048650 771155206 124825147 1496732667 276145760 320317886 1508727655 98143684) :: Second02Tail4
theorem Second02Horner3 : horner Opening1Point Second02Tail3 = (word 1861048650 771155206 124825147 1496732667 276145760 320317886 1508727655 98143684) := by
  rw [Second02Tail3]
  exact horner_step _ _ _ _ _ Second02Horner4 Second02HornerCell3
def Second02Tail2 : List WideExact := (word 849516417 316448451 377788256 1032185469 2002265279 422158467 632654250 342420065) :: Second02Tail3
theorem Second02Horner2 : horner Opening1Point Second02Tail2 = (word 164672972 1363589636 1131365794 1628861185 1486968387 409270719 1128572477 819588194) := by
  rw [Second02Tail2]
  exact horner_step _ _ _ _ _ Second02Horner3 Second02HornerCell2
def Second02Tail1 : List WideExact := (word 644320605 823179302 594217031 1505356994 201934520 1789142048 1313130210 839354771) :: Second02Tail2
theorem Second02Horner1 : horner Opening1Point Second02Tail1 = (word 759473500 1097619319 619073883 440294655 1755390627 599726007 2117493278 1797474283) := by
  rw [Second02Tail1]
  exact horner_step _ _ _ _ _ Second02Horner2 Second02HornerCell1
def Second02Tail0 : List WideExact := (word 63152437 665260882 577093454 1565959079 94980544 2111649418 1392620685 1738142342) :: Second02Tail1
theorem Second02Horner0 : horner Opening1Point Second02Tail0 = (word 462680340 1570271038 660158978 457191543 940602843 952627933 628761115 2013234363) := by
  rw [Second02Tail0]
  exact horner_step _ _ _ _ _ Second02Horner1 Second02HornerCell0
theorem Second02Spine : List.ofFn Second02Coefficients = Second02Tail0 := by rfl
theorem Second02Horner : horner Opening1Point (List.ofFn Second02Coefficients) = Second02Value := by
  rw [Second02Spine,Second02Horner0,Second02Value]
attribute [local irreducible] words
theorem Second02Actual : AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point
    (AspisR1.parentIndex (pinnedQueries ⟨2,by omega⟩)) = Second02Value := by
  have hc := second_channels (words pinnedParsed pinnedQueries).final
    (⟨4746,by omega⟩ : Fin 65536) Second02Coefficients
    (Second02Fibre.trans Second02Evaluation.symm)
  change AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point ⟨4746,by omega⟩ = _
  rw [second_curve_horner _ _ _ _ hc,Second02Horner]
#print axioms Second02Selected
#print axioms Second02Packed
#print axioms Second02Decode
#print axioms Second02Fibre
#print axioms Second02X0
#print axioms Second02X1
#print axioms Second02X2
#print axioms Second02Evaluation
#print axioms Second02Horner
#print axioms Second02Actual
end AspisRefine.PinnedArithmetic
