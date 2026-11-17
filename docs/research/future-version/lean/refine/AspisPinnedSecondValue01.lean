import AspisPinnedSecondGeometry01
import AspisPinnedSecondFoldReconstruction
import AspisPinnedTree2LeafGroup02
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
def Second01Leaf : Fin 4 → WideExact := ![(word 2036278077 345367591 1450071175 1426131683 321857501 1080401078 186977809 33963377),(word 819955697 1855934803 142501029 1891656811 211390119 875971485 1798343377 733132851),(word 1143895874 577026098 1217526964 1604650582 1412541656 2058613063 84997498 2039819723),(word 1795233984 1816161554 1466819175 1573961145 1549795735 1783661705 2046048759 1208301941)]
def Second01Coefficients : Fin 4 → WideExact := ![(word 1448840908 74880688 532358674 13487320 337025341 912790921 492220949 1003804473),(word 1417324275 371380120 1345512769 893425960 949270361 879861519 437499433 1961755423),(word 410300861 1349934553 297263466 50741480 1261475206 832434206 520130030 788510051),(word 1941249987 1854561311 1500225772 622433586 448412620 1645761673 1004124422 187778171)]
theorem Second01Selected : selectedPosition pinnedQueries 2 35903 = some 1 := by rfl
theorem Second01Packed : packed pinnedParsed pinnedQueries 2 35903 = some (slice proofBytes 11559 128) := by
  exact packed_second_selected pinnedParsed pinnedQueries 35903 1 Second01Selected
theorem Second01Decode : FoldedLeafCodec.decodeFolded (slice proofBytes 11559 128) = some Second01Leaf := by
  rw [leaf2_1Payload]
  apply (FoldedLeafCodec.decodeFolded_eq_some_iff _ _).mpr
  refine ⟨by rfl,?_⟩
  intro j
  fin_cases j
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
theorem Second01Fibre : (fun t => (words pinnedParsed pinnedQueries).final
    (AspisR1.childIndex (⟨35903,by omega⟩ : Fin 65536) t)) = Second01Leaf :=
  selected_final_fibre _ _ _ _ _ Second01Packed Second01Decode
theorem Second01X0 : SecondFoldRestoration.x0 (K := WideExact) ⟨35903,by omega⟩ = (word 384992304 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x0
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨143612,by omega⟩) = _
  rw [SecondGeometry01X0]
  rfl
theorem Second01X1 : SecondFoldRestoration.x1 (K := WideExact) ⟨35903,by omega⟩ = (word 1272838055 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x1
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨143614,by omega⟩) = _
  rw [SecondGeometry01X1]
  rfl
theorem Second01X2 : SecondFoldRestoration.x2 (K := WideExact) ⟨35903,by omega⟩ = (word 1715299288 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x2
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine17X ⟨71806,by omega⟩) = _
  rw [SecondGeometry01X2]
  rfl
theorem Second01Plus0 : (word 1448840908 74880688 532358674 13487320 337025341 912790921 492220949 1003804473) + (word 1715299288 0 0 0 0 0 0 0) * (word 410300861 1349934553 297263466 50741480 1261475206 832434206 520130030 788510051) = (word 1428116887 1100651197 796286102 1658894247 266623810 2051928105 992660593 383548114) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (703788776187927876) 1428116887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2315541777682378952) 1100651197 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (509895812110570882) 796286102 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (87036824529553560) 1658894247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2163807523018478669) 266623810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1427873801771436249) 2051928105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (892178670618639589) 992660593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1352530730064948161) 383548114 2147483647).mpr (by norm_num)
theorem Second01Product0 : (word 0 0 0 0 0 0 0 0) + (word 1715299288 0 0 0 0 0 0 0) * (word 410300861 1349934553 297263466 50741480 1261475206 832434206 520130030 788510051) = (word 2126759626 1025770509 263927428 1645406927 2077082116 1139137184 500439644 1527227288) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (703788774739086968) 2126759626 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2315541777607498264) 1025770509 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (509895811578212208) 263927428 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (87036824516066240) 1645406927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2163807522681453328) 2077082116 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1427873800858645328) 1139137184 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (892178670126418640) 500439644 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1352530729061143688) 1527227288 2147483647).mpr (by norm_num)
theorem Second01Minus0 : (word 1448840908 74880688 532358674 13487320 337025341 912790921 492220949 1003804473) - (word 2126759626 1025770509 263927428 1645406927 2077082116 1139137184 500439644 1527227288) = (word 1469564929 1196593826 268431246 515564040 407426872 1921137384 2139264952 1624060832) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-677918718) 1469564929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-950889821) 1196593826 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1631919607) 515564040 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1740056775) 407426872 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-226346263) 1921137384 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8218695) 2139264952 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-523422815) 1624060832 2147483647).mpr (by norm_num)
theorem Second01Plus1 : (word 1417324275 371380120 1345512769 893425960 949270361 879861519 437499433 1961755423) + (word 1715299288 0 0 0 0 0 0 0) * (word 1941249987 1854561311 1500225772 622433586 448412620 1645761673 1004124422 187778171) = (word 544780382 36621395 166107049 2115305309 1741441209 1789484321 1989237019 1346043055) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3329824721948433531) 544780382 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3181127696682026688) 36621395 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2573336199896363105) 166107049 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1067659887786512728) 2115305309 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (769161848765484921) 1741441209 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2822973826794450343) 1789484321 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1722373906557510969) 1989237019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (322095764979997671) 1346043055 2147483647).mpr (by norm_num)
theorem Second01Product1 : (word 0 0 0 0 0 0 0 0) + (word 1715299288 0 0 0 0 0 0 0) * (word 1941249987 1854561311 1500225772 622433586 448412620 1645761673 1004124422 187778171) = (word 1274939754 1812724922 968077927 1221879349 792170848 909622802 1551737586 1531771279) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3329824720531109256) 1274939754 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3181127696310646568) 1812724922 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2573336198550850336) 968077927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1067659886893086768) 1221879349 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (769161847816214560) 792170848 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2822973825914588824) 909622802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1722373906120011536) 1551737586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (322095763018242248) 1531771279 2147483647).mpr (by norm_num)
theorem Second01Minus1 : (word 1417324275 371380120 1345512769 893425960 949270361 879861519 437499433 1961755423) - (word 1274939754 1812724922 968077927 1221879349 792170848 909622802 1551737586 1531771279) = (word 142384521 706138845 377434842 1819030258 157099513 2117722364 1033245494 429984144) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1441344802) 706138845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-328453389) 1819030258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-29761283) 2117722364 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1114238153) 1033245494 2147483647).mpr (by norm_num)
theorem Second01Evaluation0 : (word 1428116887 1100651197 796286102 1658894247 266623810 2051928105 992660593 383548114) + (word 384992304 0 0 0 0 0 0 0) * (word 544780382 36621395 166107049 2115305309 1741441209 1789484321 1989237019 1346043055) = (word 2036278077 345367591 1450071175 1426131683 321857501 1080401078 186977809 33963377) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (209736255868297015) 2036278077 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14098956337395277) 345367591 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (63949936301436998) 1450071175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (814376266234236183) 1426131683 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (670441463600079346) 321857501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (688937693765593689) 1080401078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (765840944139562369) 186977809 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (518216217411196834) 33963377 2147483647).mpr (by norm_num)
theorem Second01EvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 384992304 0 0 0 0 0 0 0) * (word 544780382 36621395 166107049 2115305309 1741441209 1789484321 1989237019 1346043055) = (word 608161190 1392200041 653785073 1914721083 55233691 1175956620 1341800863 1797898910) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (209736254440180128) 608161190 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14098955236744080) 1392200041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (63949935505150896) 653785073 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (814376264575341936) 1914721083 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (670441463333455536) 55233691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (688937691713665584) 1175956620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (765840943146901776) 1341800863 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (518216217027648720) 1797898910 2147483647).mpr (by norm_num)
theorem Second01Evaluation1 : (word 1428116887 1100651197 796286102 1658894247 266623810 2051928105 992660593 383548114) - (word 608161190 1392200041 653785073 1914721083 55233691 1175956620 1341800863 1797898910) = (word 819955697 1855934803 142501029 1891656811 211390119 875971485 1798343377 733132851) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-291548844) 1855934803 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-255826836) 1891656811 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-349140270) 1798343377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1414350796) 733132851 2147483647).mpr (by norm_num)
theorem Second01Evaluation2 : (word 1469564929 1196593826 268431246 515564040 407426872 1921137384 2139264952 1624060832) + (word 1272838055 0 0 0 0 0 0 0) * (word 142384521 706138845 377434842 1819030258 157099513 2117722364 1033245494 429984144) = (word 1143895874 577026098 1217526964 1604650582 1412541656 2058613063 84997498 2039819723) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (181232438241311584) 1143895874 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (898800395226340301) 577026098 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (480413430448943556) 1217526964 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2315330936094432230) 1604650582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (199962238975794087) 1412541656 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2695517616744899404) 2058613063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1315154187059739122) 84997498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (547300183153860752) 2039819723 2147483647).mpr (by norm_num)
theorem Second01EvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 1272838055 0 0 0 0 0 0 0) * (word 142384521 706138845 377434842 1819030258 157099513 2117722364 1033245494 429984144) = (word 1821814592 1527915919 949095718 1089086542 1005114784 137475679 93216193 415758891) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (181232436771746655) 1821814592 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (898800394029746475) 1527915919 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (480413430180512310) 949095718 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2315330935578868190) 1089086542 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (199962238568367215) 1005114784 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2695517614823762020) 137475679 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1315154184920474170) 93216193 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (547300181529799920) 415758891 2147483647).mpr (by norm_num)
theorem Second01Evaluation3 : (word 1469564929 1196593826 268431246 515564040 407426872 1921137384 2139264952 1624060832) - (word 1821814592 1527915919 949095718 1089086542 1005114784 137475679 93216193 415758891) = (word 1795233984 1816161554 1466819175 1573961145 1549795735 1783661705 2046048759 1208301941) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-352249663) 1795233984 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-331322093) 1816161554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-680664472) 1466819175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-573522502) 1573961145 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-597687912) 1549795735 2147483647).mpr (by norm_num)
theorem Second01Evaluation : AspisV5FriConcreteEncoderCommutation.radix4Evaluate
    (SecondFoldRestoration.x0 ⟨35903,by omega⟩) (SecondFoldRestoration.x1 ⟨35903,by omega⟩)
    (SecondFoldRestoration.x2 ⟨35903,by omega⟩) Second01Coefficients = Second01Leaf := by
  rw [Second01X0,Second01X1,Second01X2]
  unfold Second01Coefficients
  rw [radix4_evaluate_normalized]
  rw [Second01Plus0,Second01Plus1]
  have p0 : (word 1715299288 0 0 0 0 0 0 0) * (word 410300861 1349934553 297263466 50741480 1261475206 832434206 520130030 788510051) = (word 2126759626 1025770509 263927428 1645406927 2077082116 1139137184 500439644 1527227288) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second01Product0
  have p1 : (word 1715299288 0 0 0 0 0 0 0) * (word 1941249987 1854561311 1500225772 622433586 448412620 1645761673 1004124422 187778171) = (word 1274939754 1812724922 968077927 1221879349 792170848 909622802 1551737586 1531771279) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second01Product1
  rw [p0,p1,Second01Minus0,Second01Minus1]
  have ep1 : (word 384992304 0 0 0 0 0 0 0) * (word 544780382 36621395 166107049 2115305309 1741441209 1789484321 1989237019 1346043055) = (word 608161190 1392200041 653785073 1914721083 55233691 1175956620 1341800863 1797898910) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second01EvalProduct1
  have ep3 : (word 1272838055 0 0 0 0 0 0 0) * (word 142384521 706138845 377434842 1819030258 157099513 2117722364 1033245494 429984144) = (word 1821814592 1527915919 949095718 1089086542 1005114784 137475679 93216193 415758891) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second01EvalProduct3
  rw [Second01Evaluation0,Second01Evaluation2,ep1,ep3,Second01Evaluation1,Second01Evaluation3]
  rfl
theorem Second01HornerCell3 : (word 1941249987 1854561311 1500225772 622433586 448412620 1645761673 1004124422 187778171) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 0 0 0 0 0 0 0 0) = (word 1941249987 1854561311 1500225772 622433586 448412620 1645761673 1004124422 187778171) := by
  rw [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,mul_zero,add_zero]
theorem Second01HornerCell2 : (word 410300861 1349934553 297263466 50741480 1261475206 832434206 520130030 788510051) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1941249987 1854561311 1500225772 622433586 448412620 1645761673 1004124422 187778171) = (word 2101336014 904377281 1414581881 485616039 1913556636 892953892 1129442366 1450162256) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6811801854699070667) 2101336014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16969819611650711984) 904377281 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (870404299256510023) 1414581881 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12796638189322523744) 485616039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1923859004623919678) 1913556636 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19670730481181160146) 892953892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (621151773349142464) 1129442366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11873488743432290841) 1450162256 2147483647).mpr (by norm_num)
theorem Second01HornerCell1 : (word 1417324275 371380120 1345512769 893425960 949270361 879861519 437499433 1961755423) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 2101336014 904377281 1414581881 485616039 1913556636 892953892 1129442366 1450162256) = (word 1097194881 87926923 504561044 1809140385 1432276152 1224810331 139409058 1645301195) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3913103037135969672) 1097194881 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22891859226065188650) 87926923 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3037452439484538014) 504561044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15882583774911840008) 1809140385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-132570039612292040) 1432276152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18352637398742846051) 1224810331 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4616938510164288615) 139409058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13686335401951890103) 1645301195 2147483647).mpr (by norm_num)
theorem Second01HornerCell0 : (word 1448840908 74880688 532358674 13487320 337025341 912790921 492220949 1003804473) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1097194881 87926923 504561044 1809140385 1432276152 1224810331 139409058 1645301195) = (word 1762909811 1406850504 200549924 22584666 239232189 1336553358 418791650 1579445220) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13161837651912533585) 1762909811 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13561938247490172879) 1406850504 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8485643545573964329) 200549924 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10869033107553221963) 22584666 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-10733738454959640254) 239232189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11010682167457912156) 1336553358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-654498327368253848) 418791650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9994017416553736219) 1579445220 2147483647).mpr (by norm_num)
def Second01Value : WideExact := (word 1762909811 1406850504 200549924 22584666 239232189 1336553358 418791650 1579445220)
attribute [local irreducible] horner word
def Second01Tail4 : List WideExact := []
theorem Second01Horner4 : horner Opening1Point Second01Tail4 = (word 0 0 0 0 0 0 0 0) := by rw [Second01Tail4,horner,word]; rfl
def Second01Tail3 : List WideExact := (word 1941249987 1854561311 1500225772 622433586 448412620 1645761673 1004124422 187778171) :: Second01Tail4
theorem Second01Horner3 : horner Opening1Point Second01Tail3 = (word 1941249987 1854561311 1500225772 622433586 448412620 1645761673 1004124422 187778171) := by
  rw [Second01Tail3]
  exact horner_step _ _ _ _ _ Second01Horner4 Second01HornerCell3
def Second01Tail2 : List WideExact := (word 410300861 1349934553 297263466 50741480 1261475206 832434206 520130030 788510051) :: Second01Tail3
theorem Second01Horner2 : horner Opening1Point Second01Tail2 = (word 2101336014 904377281 1414581881 485616039 1913556636 892953892 1129442366 1450162256) := by
  rw [Second01Tail2]
  exact horner_step _ _ _ _ _ Second01Horner3 Second01HornerCell2
def Second01Tail1 : List WideExact := (word 1417324275 371380120 1345512769 893425960 949270361 879861519 437499433 1961755423) :: Second01Tail2
theorem Second01Horner1 : horner Opening1Point Second01Tail1 = (word 1097194881 87926923 504561044 1809140385 1432276152 1224810331 139409058 1645301195) := by
  rw [Second01Tail1]
  exact horner_step _ _ _ _ _ Second01Horner2 Second01HornerCell1
def Second01Tail0 : List WideExact := (word 1448840908 74880688 532358674 13487320 337025341 912790921 492220949 1003804473) :: Second01Tail1
theorem Second01Horner0 : horner Opening1Point Second01Tail0 = (word 1762909811 1406850504 200549924 22584666 239232189 1336553358 418791650 1579445220) := by
  rw [Second01Tail0]
  exact horner_step _ _ _ _ _ Second01Horner1 Second01HornerCell0
theorem Second01Spine : List.ofFn Second01Coefficients = Second01Tail0 := by rfl
theorem Second01Horner : horner Opening1Point (List.ofFn Second01Coefficients) = Second01Value := by
  rw [Second01Spine,Second01Horner0,Second01Value]
attribute [local irreducible] words
theorem Second01Actual : AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point
    (AspisR1.parentIndex (pinnedQueries ⟨1,by omega⟩)) = Second01Value := by
  have hc := second_channels (words pinnedParsed pinnedQueries).final
    (⟨35903,by omega⟩ : Fin 65536) Second01Coefficients
    (Second01Fibre.trans Second01Evaluation.symm)
  change AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point ⟨35903,by omega⟩ = _
  rw [second_curve_horner _ _ _ _ hc,Second01Horner]
#print axioms Second01Selected
#print axioms Second01Packed
#print axioms Second01Decode
#print axioms Second01Fibre
#print axioms Second01X0
#print axioms Second01X1
#print axioms Second01X2
#print axioms Second01Evaluation
#print axioms Second01Horner
#print axioms Second01Actual
end AspisRefine.PinnedArithmetic
