import AspisPinnedSecondGeometry18
import AspisPinnedSecondFoldReconstruction
import AspisPinnedTree2LeafGroup01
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
def Second18Leaf : Fin 4 → WideExact := ![(word 1529019271 273916739 173416753 1656786136 909583329 2020431414 1497488379 71432566),(word 647624479 224411992 1739444891 364206874 1112973399 1534095287 1878737163 1785926302),(word 935174641 636225781 2083493281 1903539357 494864509 1104703587 517607753 2047968394),(word 1827403134 508410494 467354694 769405980 1261047886 979685687 1850032943 840140247)]
def Second18Coefficients : Fin 4 → WideExact := ![(word 1771676293 1484483075 579056493 636613675 407746369 872858082 362224736 1723237789),(word 1577942504 1938656666 1907180336 856384137 2106825457 525041079 445415039 570841701),(word 857132444 715779856 78022870 367224010 817561315 1253323724 1929952304 1447840505),(word 830392268 635292137 952499022 544507847 214344180 333234023 1414017746 912190198)]
theorem Second18Selected : selectedPosition pinnedQueries 2 30350 = some 18 := by rfl
theorem Second18Packed : packed pinnedParsed pinnedQueries 2 30350 = some (slice proofBytes 25703 128) := by
  exact packed_second_selected pinnedParsed pinnedQueries 30350 18 Second18Selected
theorem Second18Decode : FoldedLeafCodec.decodeFolded (slice proofBytes 25703 128) = some Second18Leaf := by
  rw [leaf2_18Payload]
  apply (FoldedLeafCodec.decodeFolded_eq_some_iff _ _).mpr
  refine ⟨by rfl,?_⟩
  intro j
  fin_cases j
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
theorem Second18Fibre : (fun t => (words pinnedParsed pinnedQueries).final
    (AspisR1.childIndex (⟨30350,by omega⟩ : Fin 65536) t)) = Second18Leaf :=
  selected_final_fibre _ _ _ _ _ Second18Packed Second18Decode
theorem Second18X0 : SecondFoldRestoration.x0 (K := WideExact) ⟨30350,by omega⟩ = (word 525966039 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x0
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨121400,by omega⟩) = _
  rw [SecondGeometry18X0]
  rfl
theorem Second18X1 : SecondFoldRestoration.x1 (K := WideExact) ⟨30350,by omega⟩ = (word 571923305 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x1
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨121402,by omega⟩) = _
  rw [SecondGeometry18X1]
  rfl
theorem Second18X2 : SecondFoldRestoration.x2 (K := WideExact) ⟨30350,by omega⟩ = (word 1101401237 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x2
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine17X ⟨60700,by omega⟩) = _
  rw [SecondGeometry18X2]
  rfl
theorem Second18Plus0 : (word 1771676293 1484483075 579056493 636613675 407746369 872858082 362224736 1723237789) + (word 1101401237 0 0 0 0 0 0 0) * (word 857132444 715779856 78022870 367224010 817561315 1253323724 1929952304 1447840505) = (word 1088321875 1322906189 956430822 1010496505 1011278364 703521527 1688112771 928679434) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (944046735866109521) 1088321875 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (788360820302564947) 1322906189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (85934486111346683) 956430822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (404460979506714045) 1010496505 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (900463044072093024) 1011278364 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1380412300847904670) 703521527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2125651855338824784) 1688112771 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1594653324908942474) 928679434 2147483647).mpr (by norm_num)
theorem Second18Product0 : (word 0 0 0 0 0 0 0 0) + (word 1101401237 0 0 0 0 0 0 0) * (word 857132444 715779856 78022870 367224010 817561315 1253323724 1929952304 1447840505) = (word 1464129229 1985906761 377374329 373882830 603531995 1978147092 1325888035 1352925292) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (944046734094433228) 1464129229 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (788360818818081872) 1985906761 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (85934485532290190) 377374329 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (404460978870100370) 373882830 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (900463043664346655) 603531995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1380412299975046588) 1978147092 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2125651854976600048) 1325888035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1594653323185704685) 1352925292 2147483647).mpr (by norm_num)
theorem Second18Minus0 : (word 1771676293 1484483075 579056493 636613675 407746369 872858082 362224736 1723237789) - (word 1464129229 1985906761 377374329 373882830 603531995 1978147092 1325888035 1352925292) = (word 307547064 1646059961 201682164 262730845 1951698021 1042194637 1183820348 370312497) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-501423686) 1646059961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-195785626) 1951698021 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1105289010) 1042194637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-963663299) 1183820348 2147483647).mpr (by norm_num)
theorem Second18Plus1 : (word 1577942504 1938656666 1907180336 856384137 2106825457 525041079 445415039 570841701) + (word 1101401237 0 0 0 0 0 0 0) * (word 830392268 635292137 952499022 544507847 214344180 333234023 1414017746 912190198) = (word 299888227 211598875 610426763 803931296 999079695 1438225944 2086267506 665804629) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (914595072748378020) 299888227 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (699711547486830135) 211598875 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1049083602979270550) 610426763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (599721617098390876) 803931296 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (236078947102576117) 999079695 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (367024365667727530) 1438225944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1557400895029766841) 2086267506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1004687413027316627) 665804629 2147483647).mpr (by norm_num)
theorem Second18Product1 : (word 0 0 0 0 0 0 0 0) + (word 1101401237 0 0 0 0 0 0 0) * (word 830392268 635292137 952499022 544507847 214344180 333234023 1414017746 912190198) = (word 869429370 420425856 850730074 2095030806 1039737885 913184865 1640852467 94962928) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (914595071170435516) 869429370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (699711545548173469) 420425856 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1049083601072090214) 850730074 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (599721616242006739) 2095030806 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (236078944995750660) 1039737885 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (367024365142686451) 913184865 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1557400894584351802) 1640852467 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1004687412456474926) 94962928 2147483647).mpr (by norm_num)
theorem Second18Minus1 : (word 1577942504 1938656666 1907180336 856384137 2106825457 525041079 445415039 570841701) - (word 869429370 420425856 850730074 2095030806 1039737885 913184865 1640852467 94962928) = (word 708513134 1518230810 1056450262 908836978 1067087572 1759339861 952046219 475878773) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1238646669) 908836978 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-388143786) 1759339861 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1195437428) 952046219 2147483647).mpr (by norm_num)
theorem Second18Evaluation0 : (word 1088321875 1322906189 956430822 1010496505 1011278364 703521527 1688112771 928679434) + (word 525966039 0 0 0 0 0 0 0) * (word 299888227 211598875 610426763 803931296 999079695 1438225944 2086267506 665804629) = (word 1529019271 273916739 173416753 1656786136 909583329 2020431414 1497488379 71432566) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (157731023986244728) 1529019271 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (111293823463512314) 273916739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (321063747591132579) 173416753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (422840560395753049) 1656786136 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (525481990835756469) 909583329 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (756458003656237343) 2020431414 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1097305858113341505) 1497488379 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (350190624391673965) 71432566 2147483647).mpr (by norm_num)
theorem Second18EvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 525966039 0 0 0 0 0 0 0) * (word 299888227 211598875 610426763 803931296 999079695 1438225944 2086267506 665804629) = (word 440697396 1098494197 1364469578 646289631 2045788612 1316909887 1956859255 1290236779) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (157731022897922853) 440697396 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (111293822140606125) 1098494197 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (321063746634701757) 1364469578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (422840559385256544) 646289631 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (525481989824478105) 2045788612 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (756458002952715816) 1316909887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1097305856425228734) 1956859255 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (350190623462994531) 1290236779 2147483647).mpr (by norm_num)
theorem Second18Evaluation1 : (word 1088321875 1322906189 956430822 1010496505 1011278364 703521527 1688112771 928679434) - (word 440697396 1098494197 1364469578 646289631 2045788612 1316909887 1956859255 1290236779) = (word 647624479 224411992 1739444891 364206874 1112973399 1534095287 1878737163 1785926302) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-408038756) 1739444891 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1034510248) 1112973399 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-613388360) 1534095287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-268746484) 1878737163 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-361557345) 1785926302 2147483647).mpr (by norm_num)
theorem Second18Evaluation2 : (word 307547064 1646059961 201682164 262730845 1951698021 1042194637 1183820348 370312497) + (word 571923305 0 0 0 0 0 0 0) * (word 708513134 1518230810 1056450262 908836978 1067087572 1759339861 952046219 475878773) = (word 935174641 636225781 2083493281 1903539357 494864509 1104703587 517607753 2047968394) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (405215173540734934) 935174641 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (868311584254087011) 636225781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (604208525612838074) 2083493281 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (519785048426703135) 1903539357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (610292252854363481) 494864509 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1006207468963555242) 1104703587 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (544497421267054143) 517607753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (272166161003817262) 2047968394 2147483647).mpr (by norm_num)
theorem Second18EvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 571923305 0 0 0 0 0 0 0) * (word 708513134 1518230810 1056450262 908836978 1067087572 1759339861 952046219 475878773) = (word 627627577 1137649467 1881811117 1640808512 690650135 62508950 1481271052 1677655897) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (405215173233187870) 627627577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (868311582608027050) 1137649467 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (604208525411155910) 1881811117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (519785048163972290) 1640808512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (610292250902665460) 690650135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1006207467921360605) 62508950 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (544497420083233795) 1481271052 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (272166160633504765) 1677655897 2147483647).mpr (by norm_num)
theorem Second18Evaluation3 : (word 307547064 1646059961 201682164 262730845 1951698021 1042194637 1183820348 370312497) - (word 627627577 1137649467 1881811117 1640808512 690650135 62508950 1481271052 1677655897) = (word 1827403134 508410494 467354694 769405980 1261047886 979685687 1850032943 840140247) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-320080513) 1827403134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1680128953) 467354694 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1378077667) 769405980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-297450704) 1850032943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1307343400) 840140247 2147483647).mpr (by norm_num)
theorem Second18Evaluation : AspisV5FriConcreteEncoderCommutation.radix4Evaluate
    (SecondFoldRestoration.x0 ⟨30350,by omega⟩) (SecondFoldRestoration.x1 ⟨30350,by omega⟩)
    (SecondFoldRestoration.x2 ⟨30350,by omega⟩) Second18Coefficients = Second18Leaf := by
  rw [Second18X0,Second18X1,Second18X2]
  unfold Second18Coefficients
  rw [radix4_evaluate_normalized]
  rw [Second18Plus0,Second18Plus1]
  have p0 : (word 1101401237 0 0 0 0 0 0 0) * (word 857132444 715779856 78022870 367224010 817561315 1253323724 1929952304 1447840505) = (word 1464129229 1985906761 377374329 373882830 603531995 1978147092 1325888035 1352925292) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second18Product0
  have p1 : (word 1101401237 0 0 0 0 0 0 0) * (word 830392268 635292137 952499022 544507847 214344180 333234023 1414017746 912190198) = (word 869429370 420425856 850730074 2095030806 1039737885 913184865 1640852467 94962928) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second18Product1
  rw [p0,p1,Second18Minus0,Second18Minus1]
  have ep1 : (word 525966039 0 0 0 0 0 0 0) * (word 299888227 211598875 610426763 803931296 999079695 1438225944 2086267506 665804629) = (word 440697396 1098494197 1364469578 646289631 2045788612 1316909887 1956859255 1290236779) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second18EvalProduct1
  have ep3 : (word 571923305 0 0 0 0 0 0 0) * (word 708513134 1518230810 1056450262 908836978 1067087572 1759339861 952046219 475878773) = (word 627627577 1137649467 1881811117 1640808512 690650135 62508950 1481271052 1677655897) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second18EvalProduct3
  rw [Second18Evaluation0,Second18Evaluation2,ep1,ep3,Second18Evaluation1,Second18Evaluation3]
  rfl
theorem Second18HornerCell3 : (word 830392268 635292137 952499022 544507847 214344180 333234023 1414017746 912190198) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 0 0 0 0 0 0 0 0) = (word 830392268 635292137 952499022 544507847 214344180 333234023 1414017746 912190198) := by
  rw [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,mul_zero,add_zero]
theorem Second18HornerCell2 : (word 857132444 715779856 78022870 367224010 817561315 1253323724 1929952304 1447840505) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 830392268 635292137 952499022 544507847 214344180 333234023 1414017746 912190198) = (word 666255962 629162418 553460892 296285318 164112081 420775562 1411016490 1756979904) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3994213041795049074) 666255962 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11182693532406018214) 629162418 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1748974382370760069) 553460892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12528812650826195728) 296285318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3341102019010880515) 164112081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12809521804796978714) 420775562 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2510053289743050452) 1411016490 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7081458407993809137) 1756979904 2147483647).mpr (by norm_num)
theorem Second18HornerCell1 : (word 1577942504 1938656666 1907180336 856384137 2106825457 525041079 445415039 570841701) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 666255962 629162418 553460892 296285318 164112081 420775562 1411016490 1756979904) = (word 280450583 1785382610 1950334548 881871579 1308205843 49878524 724300795 1933239732) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7383623638003014847) 280450583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9967670725873645411) 1785382610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7549203790977036278) 1950334548 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12978582302896810794) 881871579 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5015947825097074938) 1308205843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10520470823473030407) 49878524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1898004770883228010) 724300795 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7656180149422552867) 1933239732 2147483647).mpr (by norm_num)
theorem Second18HornerCell0 : (word 1771676293 1484483075 579056493 636613675 407746369 872858082 362224736 1723237789) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 280450583 1785382610 1950334548 881871579 1308205843 49878524 724300795 1933239732) = (word 2001378175 1806504964 1218734781 437093576 1841188606 355944650 654612631 2097482468) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6341181137829009203) 2001378175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19766302940429356136) 1806504964 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6989698294945073695) 1218734781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12565585512398170592) 437093576 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6713994746616341427) 1841188606 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17571919105974290975) 355944650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-916488207477726482) 654612631 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12230192003401403706) 2097482468 2147483647).mpr (by norm_num)
def Second18Value : WideExact := (word 2001378175 1806504964 1218734781 437093576 1841188606 355944650 654612631 2097482468)
attribute [local irreducible] horner word
def Second18Tail4 : List WideExact := []
theorem Second18Horner4 : horner Opening1Point Second18Tail4 = (word 0 0 0 0 0 0 0 0) := by rw [Second18Tail4,horner,word]; rfl
def Second18Tail3 : List WideExact := (word 830392268 635292137 952499022 544507847 214344180 333234023 1414017746 912190198) :: Second18Tail4
theorem Second18Horner3 : horner Opening1Point Second18Tail3 = (word 830392268 635292137 952499022 544507847 214344180 333234023 1414017746 912190198) := by
  rw [Second18Tail3]
  exact horner_step _ _ _ _ _ Second18Horner4 Second18HornerCell3
def Second18Tail2 : List WideExact := (word 857132444 715779856 78022870 367224010 817561315 1253323724 1929952304 1447840505) :: Second18Tail3
theorem Second18Horner2 : horner Opening1Point Second18Tail2 = (word 666255962 629162418 553460892 296285318 164112081 420775562 1411016490 1756979904) := by
  rw [Second18Tail2]
  exact horner_step _ _ _ _ _ Second18Horner3 Second18HornerCell2
def Second18Tail1 : List WideExact := (word 1577942504 1938656666 1907180336 856384137 2106825457 525041079 445415039 570841701) :: Second18Tail2
theorem Second18Horner1 : horner Opening1Point Second18Tail1 = (word 280450583 1785382610 1950334548 881871579 1308205843 49878524 724300795 1933239732) := by
  rw [Second18Tail1]
  exact horner_step _ _ _ _ _ Second18Horner2 Second18HornerCell1
def Second18Tail0 : List WideExact := (word 1771676293 1484483075 579056493 636613675 407746369 872858082 362224736 1723237789) :: Second18Tail1
theorem Second18Horner0 : horner Opening1Point Second18Tail0 = (word 2001378175 1806504964 1218734781 437093576 1841188606 355944650 654612631 2097482468) := by
  rw [Second18Tail0]
  exact horner_step _ _ _ _ _ Second18Horner1 Second18HornerCell0
theorem Second18Spine : List.ofFn Second18Coefficients = Second18Tail0 := by rfl
theorem Second18Horner : horner Opening1Point (List.ofFn Second18Coefficients) = Second18Value := by
  rw [Second18Spine,Second18Horner0,Second18Value]
attribute [local irreducible] words
theorem Second18Actual : AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point
    (AspisR1.parentIndex (pinnedQueries ⟨18,by omega⟩)) = Second18Value := by
  have hc := second_channels (words pinnedParsed pinnedQueries).final
    (⟨30350,by omega⟩ : Fin 65536) Second18Coefficients
    (Second18Fibre.trans Second18Evaluation.symm)
  change AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point ⟨30350,by omega⟩ = _
  rw [second_curve_horner _ _ _ _ hc,Second18Horner]
#print axioms Second18Selected
#print axioms Second18Packed
#print axioms Second18Decode
#print axioms Second18Fibre
#print axioms Second18X0
#print axioms Second18X1
#print axioms Second18X2
#print axioms Second18Evaluation
#print axioms Second18Horner
#print axioms Second18Actual
end AspisRefine.PinnedArithmetic
