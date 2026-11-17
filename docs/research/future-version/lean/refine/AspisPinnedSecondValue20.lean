import AspisPinnedSecondGeometry20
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
def Second20Leaf : Fin 4 → WideExact := ![(word 1881013871 1035744860 61994810 516246280 1034365289 2104827552 180378599 205634030),(word 1298452439 1385624847 792921737 403206733 930822985 1931064183 1155485318 1850110454),(word 806800040 771650944 1653048457 661738300 1848833310 1166442929 1024369118 896436944),(word 2061788922 38071859 656236101 1287196094 887181103 1432278893 1244384249 410263093)]
def Second20Coefficients : Fin 4 → WideExact := ![(word 1512013818 1881514951 1327921188 180225940 638429760 48040654 901154321 1377482042),(word 1227897725 1343404699 345272819 438726820 402546080 159954111 1661947580 1941386890),(word 731474507 125525760 1727134486 771136340 484135697 2073254269 1130705556 1157382298),(word 1521563840 1257311598 1911638 736291917 933194349 529098541 878810027 698028068)]
theorem Second20Selected : selectedPosition pinnedQueries 2 17869 = some 20 := by rfl
theorem Second20Packed : packed pinnedParsed pinnedQueries 2 17869 = some (slice proofBytes 27367 128) := by
  rw [packed,Second20Selected]
  change some (slice (slice proofBytes 26695 832) 672 128) = _
  rw [slice_slice proofBytes 26695 832 672 128 (by omega)]
theorem Second20Decode : FoldedLeafCodec.decodeFolded (slice proofBytes 27367 128) = some Second20Leaf := by
  rw [leaf2_20Payload]
  apply FoldedLeafCodec.decodeFolded_eq_some_iff.mpr
  refine ⟨by rfl,?_⟩
  intro j
  fin_cases j
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
theorem Second20Fibre : (fun t => (words pinnedParsed pinnedQueries).final
    (AspisR1.childIndex (⟨17869,by omega⟩ : Fin 65536) t)) = Second20Leaf :=
  selected_final_fibre _ _ _ _ _ Second20Packed Second20Decode
theorem Second20X0 : SecondFoldRestoration.x0 (K := WideExact) ⟨17869,by omega⟩ = (word 686221655 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x0
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (_ ⟨71476,by omega⟩) = _
  rw [SecondGeometry20X0]
  rfl
theorem Second20X1 : SecondFoldRestoration.x1 (K := WideExact) ⟨17869,by omega⟩ = (word 1541711733 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x1
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (_ ⟨71478,by omega⟩) = _
  rw [SecondGeometry20X1]
  rfl
theorem Second20X2 : SecondFoldRestoration.x2 (K := WideExact) ⟨17869,by omega⟩ = (word 875224046 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x2
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (_ ⟨35738,by omega⟩) = _
  rw [SecondGeometry20X2]
  rfl
theorem Second20NegX0 : (word 0 0 0 0 0 0 0 0) - (word 686221655 0 0 0 0 0 0 0) = (word 1461261992 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-686221655) 1461261992 2147483647).mpr (by norm_num)
theorem Second20Negative0 : -(word 686221655 0 0 0 0 0 0 0) = (word 1461261992 0 0 0 0 0 0 0) := by
  simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_sub] using Second20NegX0
theorem Second20NegX1 : (word 0 0 0 0 0 0 0 0) - (word 1541711733 0 0 0 0 0 0 0) = (word 605771914 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1541711733) 605771914 2147483647).mpr (by norm_num)
theorem Second20Negative1 : -(word 1541711733 0 0 0 0 0 0 0) = (word 605771914 0 0 0 0 0 0 0) := by
  simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_sub] using Second20NegX1
theorem Second20Plus0 : (word 1512013818 1881514951 1327921188 180225940 638429760 48040654 901154321 1377482042) + (word 875224046 0 0 0 0 0 0 0) * (word 731474507 125525760 1727134486 771136340 484135697 2073254269 1130705556 1157382298) = (word 1589733155 136943030 1501200097 1533468330 982594137 944204044 1741673782 1027872242) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (640204079074409140) 1589733155 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (109863165425939911) 136943030 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1511629634150971544) 1501200097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (674917067692657580) 1533468330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (423727204179799822) 982594137 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1814561989748993028) 944204044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (989620692458153897) 1741673782 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1012968819001819750) 1027872242 2147483647).mpr (by norm_num)
theorem Second20Product0 : (word 0 0 0 0 0 0 0 0) + (word 875224046 0 0 0 0 0 0 0) * (word 731474507 125525760 1727134486 771136340 484135697 2073254269 1130705556 1157382298) = (word 77719337 402911726 173278909 1353242390 344164377 896163390 840519461 1797873847) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (640204077562395322) 77719337 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (109863163544424960) 402911726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1511629632823050356) 173278909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (674917067512431640) 1353242390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (423727203541370062) 344164377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1814561989700952374) 896163390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (989620691556999576) 840519461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1012968817624337708) 1797873847 2147483647).mpr (by norm_num)
theorem Second20Minus0 : (word 1512013818 1881514951 1327921188 180225940 638429760 48040654 901154321 1377482042) - (word 77719337 402911726 173278909 1353242390 344164377 896163390 840519461 1797873847) = (word 1434294481 1478603225 1154642279 974467197 294265383 1299360911 60634860 1727091842) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1173016450) 974467197 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-848122736) 1299360911 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-420391805) 1727091842 2147483647).mpr (by norm_num)
theorem Second20Plus1 : (word 1227897725 1343404699 345272819 438726820 402546080 159954111 1661947580 1941386890) + (word 875224046 0 0 0 0 0 0 0) * (word 1521563840 1257311598 1911638 736291917 933194349 529098541 878810027 698028068) = (word 703961862 1564562992 938291526 29942039 1590423827 80117957 444665529 1334571247) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1331709261519994365) 703961862 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1100429345227690207) 1564562992 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1673111890120167) 938291526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (644420391072563002) 29942039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (816754134238662134) 1590423827 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (463079765946670997) 80117957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (769155669158256822) 444665529 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (610930951837910018) 1334571247 2147483647).mpr (by norm_num)
theorem Second20Product1 : (word 0 0 0 0 0 0 0 0) + (word 875224046 0 0 0 0 0 0 0) * (word 1521563840 1257311598 1911638 736291917 933194349 529098541 878810027 698028068) = (word 1623547784 221158293 593018707 1738698866 1187877747 2067647493 930201596 1540668004) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1331709260292096640) 1623547784 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1100429343884285508) 221158293 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1673111544847348) 593018707 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (644420390633836182) 1738698866 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (816754133836116054) 1187877747 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (463079765786716886) 2067647493 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (769155667496309242) 930201596 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (610930949896523128) 1540668004 2147483647).mpr (by norm_num)
theorem Second20Minus1 : (word 1227897725 1343404699 345272819 438726820 402546080 159954111 1661947580 1941386890) - (word 1623547784 221158293 593018707 1738698866 1187877747 2067647493 930201596 1540668004) = (word 1751833588 1122246406 1899737759 847511601 1362151980 239790265 731745984 400718886) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-395650059) 1751833588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-247745888) 1899737759 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1299972046) 847511601 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-785331667) 1362151980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1907693382) 239790265 2147483647).mpr (by norm_num)
theorem Second20Evaluation0 : (word 1589733155 136943030 1501200097 1533468330 982594137 944204044 1741673782 1027872242) + (word 686221655 0 0 0 0 0 0 0) * (word 703961862 1564562992 938291526 29942039 1590423827 80117957 444665529 1334571247) = (word 1881013871 1035744860 61994810 516246280 1034365289 2104827552 180378599 205634030) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (483073875588254765) 1881013871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1073637005858934790) 1035744860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (643875965345395627) 61994810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20546877090122875) 516246280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1091383271697967822) 1034365289 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (54978677991962879) 2104827552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (305139116973504277) 180378599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (915811690859626027) 205634030 2147483647).mpr (by norm_num)
theorem Second20Evaluation1 : (word 1589733155 136943030 1501200097 1533468330 982594137 944204044 1741673782 1027872242) + (word 1461261992 0 0 0 0 0 0 0) * (word 703961862 1564562992 938291526 29942039 1590423827 80117957 444665529 1334571247) = (word 1298452439 1385624847 792921737 403206733 930822985 1931064183 1155485318 1850110454) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1028672714347882259) 1298452439 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2286236434436343094) 1385624847 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1371089745860679889) 792921737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (43753165087150018) 403206733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2324025890548877521) 930822985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (117073326384994388) 1931064183 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (649772838421947550) 1155485318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1950158239885016266) 1850110454 2147483647).mpr (by norm_num)
theorem Second20Evaluation2 : (word 1434294481 1478603225 1154642279 974467197 294265383 1299360911 60634860 1727091842) + (word 1541711733 0 0 0 0 0 0 0) * (word 1751833588 1122246406 1899737759 847511601 1362151980 239790265 731745984 400718886) = (word 806800040 771650944 1653048457 661738300 1848833310 1166442929 1024369118 896436944) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2700822398317382485) 806800040 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1730180452925884823) 771650944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2928847993828068626) 1653048457 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1306618580089781730) 661738300 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2100045689989446723) 1848833310 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (369687466309040156) 1166442929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1128141369169065132) 1024369118 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (617793009907981280) 896436944 2147483647).mpr (by norm_num)
theorem Second20Evaluation3 : (word 1434294481 1478603225 1154642279 974467197 294265383 1299360911 60634860 1727091842) + (word 605771914 0 0 0 0 0 0 0) * (word 1751833588 1122246406 1899737759 847511601 1362151980 239790265 731745984 400718886) = (word 2061788922 38071859 656236101 1287196094 887181103 1432278893 1244384249 410263093) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1061211587046541913) 2061788922 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (679825354820844309) 38071859 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1150807779522143005) 656236101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (513398725649441511) 1287196094 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (825153412377755103) 887181103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (145258209086978121) 1432278893 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (443271165350128236) 1244384249 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (242744248275259646) 410263093 2147483647).mpr (by norm_num)
theorem Second20Evaluation : AspisV5FriConcreteEncoderCommutation.radix4Evaluate
    (SecondFoldRestoration.x0 ⟨17869,by omega⟩) (SecondFoldRestoration.x1 ⟨17869,by omega⟩)
    (SecondFoldRestoration.x2 ⟨17869,by omega⟩) Second20Coefficients = Second20Leaf := by
  rw [Second20X0,Second20X1,Second20X2]
  unfold Second20Coefficients
  rw [radix4_evaluate_normalized]
  rw [Second20Plus0,Second20Plus1,Second20Negative0,Second20Negative1]
  have p0 : (word 875224046 0 0 0 0 0 0 0) * (word 731474507 125525760 1727134486 771136340 484135697 2073254269 1130705556 1157382298) = (word 77719337 402911726 173278909 1353242390 344164377 896163390 840519461 1797873847) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second20Product0
  have p1 : (word 875224046 0 0 0 0 0 0 0) * (word 1521563840 1257311598 1911638 736291917 933194349 529098541 878810027 698028068) = (word 1623547784 221158293 593018707 1738698866 1187877747 2067647493 930201596 1540668004) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second20Product1
  rw [p0,p1,Second20Minus0,Second20Minus1,Second20Evaluation0,Second20Evaluation1,Second20Evaluation2,Second20Evaluation3]
  rfl
theorem Second20HornerCell3 : (word 1521563840 1257311598 1911638 736291917 933194349 529098541 878810027 698028068) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 0 0 0 0 0 0 0 0) = (word 1521563840 1257311598 1911638 736291917 933194349 529098541 878810027 698028068) := by
  rw [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,mul_zero,add_zero]
theorem Second20HornerCell2 : (word 731474507 125525760 1727134486 771136340 484135697 2073254269 1130705556 1157382298) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1521563840 1257311598 1911638 736291917 933194349 529098541 878810027 698028068) = (word 166797761 1754094902 1505420084 527244643 1270350377 175578730 1026476518 970020515) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3275777520676573605) 166797761 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12569868592539702126) 1754094902 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2980418309361235832) 1505420084 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11542951562108961485) 527244643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4450195257640055761) 1270350377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8133496198955214594) 175578730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (797858476604369353) 1026476518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8674661352944183693) 970020515 2147483647).mpr (by norm_num)
theorem Second20HornerCell1 : (word 1227897725 1343404699 345272819 438726820 402546080 159954111 1661947580 1941386890) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 166797761 1754094902 1505420084 527244643 1270350377 175578730 1026476518 970020515) = (word 795204844 294865123 843619651 785427223 1804644547 1291536393 1313221117 584924275) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3137966850105772704) 795204844 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19091516963750274513) 294865123 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2081080849040960185) 843619651 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12004886547651154345) 785427223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2752908832027359037) 1804644547 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14905550262721903115) 1291536393 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-226340797940864639) 1313221117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9334887468056764174) 584924275 2147483647).mpr (by norm_num)
theorem Second20HornerCell0 : (word 1512013818 1881514951 1327921188 180225940 638429760 48040654 901154321 1377482042) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 795204844 294865123 843619651 785427223 1804644547 1291536393 1313221117 584924275) = (word 103522102 551816184 813519252 1052641604 842002380 1687878920 794133548 1468305330) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6714567548814655888) 103522102 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20357422332979698802) 551816184 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-25123079660252110) 813519252 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14556713467688410549) 1052641604 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-790851944265332965) 842002380 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14073291618513730738) 1687878920 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2848232268609592283) 794133548 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8065508457121819974) 1468305330 2147483647).mpr (by norm_num)
def Second20Value : WideExact := (word 103522102 551816184 813519252 1052641604 842002380 1687878920 794133548 1468305330)
theorem Second20Horner : horner Opening1Point (List.ofFn Second20Coefficients) = Second20Value := by
  have spine : List.ofFn Second20Coefficients = [(word 1512013818 1881514951 1327921188 180225940 638429760 48040654 901154321 1377482042),(word 1227897725 1343404699 345272819 438726820 402546080 159954111 1661947580 1941386890),(word 731474507 125525760 1727134486 771136340 484135697 2073254269 1130705556 1157382298),(word 1521563840 1257311598 1911638 736291917 933194349 529098541 878810027 698028068)] := by rfl
  rw [spine]
  rw [horner,horner,horner,horner,horner]
  change (word 1512013818 1881514951 1327921188 180225940 638429760 48040654 901154321 1377482042)+(word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045)*((word 1227897725 1343404699 345272819 438726820 402546080 159954111 1661947580 1941386890)+(word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045)*((word 731474507 125525760 1727134486 771136340 484135697 2073254269 1130705556 1157382298)+(word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045)*((word 1521563840 1257311598 1911638 736291917 933194349 529098541 878810027 698028068)+(word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045)*(word 0 0 0 0 0 0 0 0)))) = _
  rw [Second20HornerCell3]
  rw [Second20HornerCell2]
  rw [Second20HornerCell1]
  rw [Second20HornerCell0]
theorem Second20Actual : AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point
    (AspisR1.parentIndex (pinnedQueries ⟨20,by omega⟩)) = Second20Value := by
  have hc := second_channels (words pinnedParsed pinnedQueries).final
    (⟨17869,by omega⟩ : Fin 65536) Second20Coefficients
    (Second20Fibre.trans Second20Evaluation.symm)
  change AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point ⟨17869,by omega⟩ = _
  rw [second_curve_horner _ _ _ _ hc,Second20Horner]
#print axioms Second20Selected
#print axioms Second20Packed
#print axioms Second20Decode
#print axioms Second20Fibre
#print axioms Second20X0
#print axioms Second20X1
#print axioms Second20X2
#print axioms Second20Evaluation
#print axioms Second20Horner
#print axioms Second20Actual
end AspisRefine.PinnedArithmetic
