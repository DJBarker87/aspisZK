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
def Second18Leaf : Fin 4 → WideExact := ![(word 1529019271 273916739 173416753 1656786136 909583329 2020431414 1497488379 71432566),(word 647624479 224411992 1739444891 364206874 1112973399 1534095287 1878737163 1785926302),(word 935174641 636225781 2083493281 1903539357 494864509 1104703587 517607753 2047968394),(word 1827403134 508410494 467354694 769405980 1261047886 979685687 1850032943 840140247)]
def Second18Coefficients : Fin 4 → WideExact := ![(word 1771676293 1484483075 579056493 636613675 407746369 872858082 362224736 1723237789),(word 1577942504 1938656666 1907180336 856384137 2106825457 525041079 445415039 570841701),(word 857132444 715779856 78022870 367224010 817561315 1253323724 1929952304 1447840505),(word 830392268 635292137 952499022 544507847 214344180 333234023 1414017746 912190198)]
theorem Second18Selected : selectedPosition pinnedQueries 2 30350 = some 18 := by rfl
theorem Second18Packed : packed pinnedParsed pinnedQueries 2 30350 = some (slice proofBytes 25703 128) := by
  rw [packed,Second18Selected]
  change some (slice (slice proofBytes 25031 832) 672 128) = _
  rw [slice_slice proofBytes 25031 832 672 128 (by omega)]
theorem Second18Decode : FoldedLeafCodec.decodeFolded (slice proofBytes 25703 128) = some Second18Leaf := by
  rw [leaf2_18Payload]
  apply FoldedLeafCodec.decodeFolded_eq_some_iff.mpr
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
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (_ ⟨121400,by omega⟩) = _
  rw [SecondGeometry18X0]
  rfl
theorem Second18X1 : SecondFoldRestoration.x1 (K := WideExact) ⟨30350,by omega⟩ = (word 571923305 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x1
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (_ ⟨121402,by omega⟩) = _
  rw [SecondGeometry18X1]
  rfl
theorem Second18X2 : SecondFoldRestoration.x2 (K := WideExact) ⟨30350,by omega⟩ = (word 1101401237 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x2
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (_ ⟨60700,by omega⟩) = _
  rw [SecondGeometry18X2]
  rfl
theorem Second18NegX0 : (word 0 0 0 0 0 0 0 0) - (word 525966039 0 0 0 0 0 0 0) = (word 1621517608 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-525966039) 1621517608 2147483647).mpr (by norm_num)
theorem Second18Negative0 : -(word 525966039 0 0 0 0 0 0 0) = (word 1621517608 0 0 0 0 0 0 0) := by
  simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_sub] using Second18NegX0
theorem Second18NegX1 : (word 0 0 0 0 0 0 0 0) - (word 571923305 0 0 0 0 0 0 0) = (word 1575560342 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-571923305) 1575560342 2147483647).mpr (by norm_num)
theorem Second18Negative1 : -(word 571923305 0 0 0 0 0 0 0) = (word 1575560342 0 0 0 0 0 0 0) := by
  simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_sub] using Second18NegX1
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
theorem Second18Evaluation1 : (word 1088321875 1322906189 956430822 1010496505 1011278364 703521527 1688112771 928679434) + (word 1621517608 0 0 0 0 0 0 0) * (word 299888227 211598875 610426763 803931296 999079695 1438225944 2086267506 665804629) = (word 647624479 224411992 1739444891 364206874 1112973399 1534095287 1878737163 1785926302) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (486274041600722891) 647624479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (343111302968397189) 224411992 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (989817745555373726) 1739444891 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1303588753096756473) 364206874 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1620025318249047924) 1112973399 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2332108693181943479) 1534095287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3382919497665358419) 1878737163 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1079613930340086866) 1785926302 2147483647).mpr (by norm_num)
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
theorem Second18Evaluation3 : (word 307547064 1646059961 201682164 262730845 1951698021 1042194637 1183820348 370312497) + (word 1575560342 0 0 0 0 0 0 0) * (word 708513134 1518230810 1056450262 908836978 1067087572 1759339861 952046219 475878773) = (word 1827403134 508410494 467354694 769405980 1261047886 979685687 1850032943 840140247) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1116305196024078892) 1827403134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2392064255884596981) 508410494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1664501136304391768) 467354694 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1431927500142657321) 769405980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1681260861835967645) 1261047886 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2771946114133587099) 979685687 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1500006267591267246) 1850032943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (749775722708732863) 840140247 2147483647).mpr (by norm_num)
theorem Second18Evaluation : AspisV5FriConcreteEncoderCommutation.radix4Evaluate
    (SecondFoldRestoration.x0 ⟨30350,by omega⟩) (SecondFoldRestoration.x1 ⟨30350,by omega⟩)
    (SecondFoldRestoration.x2 ⟨30350,by omega⟩) Second18Coefficients = Second18Leaf := by
  rw [Second18X0,Second18X1,Second18X2]
  unfold Second18Coefficients
  rw [radix4_evaluate_normalized]
  rw [Second18Plus0,Second18Plus1,Second18Negative0,Second18Negative1]
  have p0 : (word 1101401237 0 0 0 0 0 0 0) * (word 857132444 715779856 78022870 367224010 817561315 1253323724 1929952304 1447840505) = (word 1464129229 1985906761 377374329 373882830 603531995 1978147092 1325888035 1352925292) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second18Product0
  have p1 : (word 1101401237 0 0 0 0 0 0 0) * (word 830392268 635292137 952499022 544507847 214344180 333234023 1414017746 912190198) = (word 869429370 420425856 850730074 2095030806 1039737885 913184865 1640852467 94962928) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second18Product1
  rw [p0,p1,Second18Minus0,Second18Minus1,Second18Evaluation0,Second18Evaluation1,Second18Evaluation2,Second18Evaluation3]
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
theorem Second18Horner : horner Opening1Point (List.ofFn Second18Coefficients) = Second18Value := by
  have spine : List.ofFn Second18Coefficients = [(word 1771676293 1484483075 579056493 636613675 407746369 872858082 362224736 1723237789),(word 1577942504 1938656666 1907180336 856384137 2106825457 525041079 445415039 570841701),(word 857132444 715779856 78022870 367224010 817561315 1253323724 1929952304 1447840505),(word 830392268 635292137 952499022 544507847 214344180 333234023 1414017746 912190198)] := by rfl
  rw [spine]
  rw [horner,horner,horner,horner,horner]
  change (word 1771676293 1484483075 579056493 636613675 407746369 872858082 362224736 1723237789)+(word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045)*((word 1577942504 1938656666 1907180336 856384137 2106825457 525041079 445415039 570841701)+(word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045)*((word 857132444 715779856 78022870 367224010 817561315 1253323724 1929952304 1447840505)+(word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045)*((word 830392268 635292137 952499022 544507847 214344180 333234023 1414017746 912190198)+(word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045)*(word 0 0 0 0 0 0 0 0)))) = _
  rw [Second18HornerCell3]
  rw [Second18HornerCell2]
  rw [Second18HornerCell1]
  rw [Second18HornerCell0]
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
