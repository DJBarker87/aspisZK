import AspisPinnedSecondGeometry13
import AspisPinnedSecondFoldReconstruction
import AspisPinnedTree2LeafGroup04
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
def Second13Leaf : Fin 4 → WideExact := ![(word 1369497175 1387041262 9614621 651935617 345959361 1659746013 1953289888 431560052),(word 428140654 1736749721 474951345 1395282482 1969134105 1718547023 475131266 436310655),(word 154256655 1909662140 2105074355 874911123 1999883821 728504113 110237127 1410464981),(word 323372245 1571937494 1318937971 1352961402 1315708543 1777606212 454572296 474250966)]
def Second13Coefficients : Fin 4 → WideExact := ![(word 1105687594 40734919 977144573 1068772656 333929634 2007971752 1285178556 1761888487),(word 554077660 412694895 175550999 2120256333 305740424 530930464 1313954701 1173994914),(word 1560519664 2109145725 2070248076 1981402852 432868624 1428633378 1714172350 116800969),(word 954188010 158387406 435341462 1372796997 1793882752 1920165150 337825646 815326066)]
theorem Second13Selected : selectedPosition pinnedQueries 2 54177 = some 13 := by rfl
theorem Second13Packed : packed pinnedParsed pinnedQueries 2 54177 = some (slice proofBytes 21543 128) := by
  exact packed_second_selected pinnedParsed pinnedQueries 54177 13 Second13Selected
theorem Second13Decode : FoldedLeafCodec.decodeFolded (slice proofBytes 21543 128) = some Second13Leaf := by
  rw [leaf2_13Payload]
  apply (FoldedLeafCodec.decodeFolded_eq_some_iff _ _).mpr
  refine ⟨by rfl,?_⟩
  intro j
  fin_cases j
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
theorem Second13Fibre : (fun t => (words pinnedParsed pinnedQueries).final
    (AspisR1.childIndex (⟨54177,by omega⟩ : Fin 65536) t)) = Second13Leaf :=
  selected_final_fibre _ _ _ _ _ Second13Packed Second13Decode
theorem Second13X0 : SecondFoldRestoration.x0 (K := WideExact) ⟨54177,by omega⟩ = (word 407402936 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x0
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨216708,by omega⟩) = _
  rw [SecondGeometry13X0]
  rfl
theorem Second13X1 : SecondFoldRestoration.x1 (K := WideExact) ⟨54177,by omega⟩ = (word 1839986603 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x1
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨216710,by omega⟩) = _
  rw [SecondGeometry13X1]
  rfl
theorem Second13X2 : SecondFoldRestoration.x2 (K := WideExact) ⟨54177,by omega⟩ = (word 1811256795 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x2
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine17X ⟨108354,by omega⟩) = _
  rw [SecondGeometry13X2]
  rfl
theorem Second13Plus0 : (word 1105687594 40734919 977144573 1068772656 333929634 2007971752 1285178556 1761888487) + (word 1811256795 0 0 0 0 0 0 0) * (word 1560519664 2109145725 2070248076 1981402852 432868624 1428633378 1714172350 116800969) = (word 1972560738 488153668 242282983 2097350873 1157546733 1689146518 1214210577 1507677177) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2826501846256804474) 1972560738 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3820204526092186294) 488153668 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3749750895967820993) 242282983 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3588829380386151996) 2097350873 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (784036236896229714) 1157546733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2587621915474275262) 1689146518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3104806318023796806) 1214210577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (211556550525722842) 1507677177 2147483647).mpr (by norm_num)
theorem Second13Product0 : (word 0 0 0 0 0 0 0 0) + (word 1811256795 0 0 0 0 0 0 0) * (word 1560519664 2109145725 2070248076 1981402852 432868624 1428633378 1714172350 116800969) = (word 866873144 447418749 1412622057 1028578217 823617099 1828658413 2076515668 1893272337) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2826501845151116880) 866873144 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3820204526051451375) 447418749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3749750894990676420) 1412622057 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3588829379317379340) 1028578217 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (784036236562300080) 823617099 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2587621913466303510) 1828658413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3104806316738618250) 2076515668 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (211556548763834355) 1893272337 2147483647).mpr (by norm_num)
theorem Second13Minus0 : (word 1105687594 40734919 977144573 1068772656 333929634 2007971752 1285178556 1761888487) - (word 866873144 447418749 1412622057 1028578217 823617099 1828658413 2076515668 1893272337) = (word 238814450 1740799817 1712006163 40194439 1657796182 179313339 1356146535 2016099797) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-406683830) 1740799817 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-435477484) 1712006163 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-489687465) 1657796182 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-791337112) 1356146535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-131383850) 2016099797 2147483647).mpr (by norm_num)
theorem Second13Plus1 : (word 554077660 412694895 175550999 2120256333 305740424 530930464 1313954701 1173994914) + (word 1811256795 0 0 0 0 0 0 0) * (word 954188010 158387406 435341462 1372796997 1793882752 1920165150 337825646 815326066) = (word 564326955 1986575314 1264080171 1675519604 1149327936 1651859247 1511362625 1346155986) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1728279517374105610) 564326955 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (286880265772618665) 1986575314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (788515181368285289) 1264080171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2486487891092100948) 1675519604 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3249182324299040264) 1149327936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3477912175990624714) 1651859247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (611888998156719271) 1511362625 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1476764878357113384) 1346155986 2147483647).mpr (by norm_num)
theorem Second13Product1 : (word 0 0 0 0 0 0 0 0) + (word 1811256795 0 0 0 0 0 0 0) * (word 954188010 158387406 435341462 1372796997 1793882752 1920165150 337825646 815326066) = (word 10249295 1573880419 1088529172 1702746918 843587512 1120928783 197407924 172161072) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1728279516820027950) 10249295 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (286880265359923770) 1573880419 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (788515181192734290) 1088529172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2486487888971844615) 1702746918 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3249182323993299840) 843587512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3477912175459694250) 1120928783 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (611888996842764570) 197407924 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1476764877183118470) 172161072 2147483647).mpr (by norm_num)
theorem Second13Minus1 : (word 554077660 412694895 175550999 2120256333 305740424 530930464 1313954701 1173994914) - (word 10249295 1573880419 1088529172 1702746918 843587512 1120928783 197407924 172161072) = (word 543828365 986298123 1234505474 417509415 1609636559 1557485328 1116546777 1001833842) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1161185524) 986298123 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-912978173) 1234505474 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-537847088) 1609636559 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-589998319) 1557485328 2147483647).mpr (by norm_num)
theorem Second13Evaluation0 : (word 1972560738 488153668 242282983 2097350873 1157546733 1689146518 1214210577 1507677177) + (word 407402936 0 0 0 0 0 0 0) * (word 564326955 1986575314 1264080171 1675519604 1149327936 1651859247 1511362625 1346155986) = (word 1369497175 1387041262 9614621 651935617 345959361 1659746013 1953289888 431560052) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (229908460303500618) 1369497175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (809336615996875572) 1387041262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (514989973247065039) 9614621 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (682611608092508217) 651935617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (468239576710766829) 345959361 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (672972308775695710) 1659746013 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (615733571999877577) 1953289888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (548427902518052073) 431560052 2147483647).mpr (by norm_num)
theorem Second13EvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 407402936 0 0 0 0 0 0 0) * (word 564326955 1986575314 1264080171 1675519604 1149327936 1651859247 1511362625 1346155986) = (word 1544420084 898887594 1914815285 702068391 1335896275 2118083142 739079311 1071366522) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (229908458330939880) 1544420084 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (809336615508721904) 898887594 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (514989973004782056) 1914815285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (682611605995157344) 702068391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (468239575553220096) 1335896275 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (672972307086549192) 2118083142 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (615733570785667000) 739079311 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (548427901010374896) 1071366522 2147483647).mpr (by norm_num)
theorem Second13Evaluation1 : (word 1972560738 488153668 242282983 2097350873 1157546733 1689146518 1214210577 1507677177) - (word 1544420084 898887594 1914815285 702068391 1335896275 2118083142 739079311 1071366522) = (word 428140654 1736749721 474951345 1395282482 1969134105 1718547023 475131266 436310655) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-410733926) 1736749721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1672532302) 474951345 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-178349542) 1969134105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-428936624) 1718547023 2147483647).mpr (by norm_num)
theorem Second13Evaluation2 : (word 238814450 1740799817 1712006163 40194439 1657796182 179313339 1356146535 2016099797) + (word 1839986603 0 0 0 0 0 0 0) * (word 543828365 986298123 1234505474 417509415 1609636559 1557485328 1116546777 1001833842) = (word 154256655 1909662140 2105074355 874911123 1999883821 728504113 110237127 1410464981) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1000636906170208545) 154256655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1814775334624845986) 1909662140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2271473535202170985) 2105074355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (768211730266561684) 874911123 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2961709705916815259) 1999883821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2865752138068374123) 728504113 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2054431112658975066) 110237127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1843360849728118523) 1410464981 2147483647).mpr (by norm_num)
theorem Second13EvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 1839986603 0 0 0 0 0 0 0) * (word 543828365 986298123 1234505474 417509415 1609636559 1557485328 1116546777 1001833842) = (word 2062925852 168862323 393068192 834716684 342087639 549190774 901574239 1541848831) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1000636905931394095) 2062925852 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1814775332884046169) 168862323 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2271473533490164822) 393068192 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (768211730226367245) 834716684 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2961709704259019077) 342087639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2865752137889060784) 549190774 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2054431111302828531) 901574239 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1843360847712018726) 1541848831 2147483647).mpr (by norm_num)
theorem Second13Evaluation3 : (word 238814450 1740799817 1712006163 40194439 1657796182 179313339 1356146535 2016099797) - (word 2062925852 168862323 393068192 834716684 342087639 549190774 901574239 1541848831) = (word 323372245 1571937494 1318937971 1352961402 1315708543 1777606212 454572296 474250966) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1824111402) 323372245 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-794522245) 1352961402 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-369877435) 1777606212 2147483647).mpr (by norm_num)
theorem Second13Evaluation : AspisV5FriConcreteEncoderCommutation.radix4Evaluate
    (SecondFoldRestoration.x0 ⟨54177,by omega⟩) (SecondFoldRestoration.x1 ⟨54177,by omega⟩)
    (SecondFoldRestoration.x2 ⟨54177,by omega⟩) Second13Coefficients = Second13Leaf := by
  rw [Second13X0,Second13X1,Second13X2]
  unfold Second13Coefficients
  rw [radix4_evaluate_normalized]
  rw [Second13Plus0,Second13Plus1]
  have p0 : (word 1811256795 0 0 0 0 0 0 0) * (word 1560519664 2109145725 2070248076 1981402852 432868624 1428633378 1714172350 116800969) = (word 866873144 447418749 1412622057 1028578217 823617099 1828658413 2076515668 1893272337) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second13Product0
  have p1 : (word 1811256795 0 0 0 0 0 0 0) * (word 954188010 158387406 435341462 1372796997 1793882752 1920165150 337825646 815326066) = (word 10249295 1573880419 1088529172 1702746918 843587512 1120928783 197407924 172161072) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second13Product1
  rw [p0,p1,Second13Minus0,Second13Minus1]
  have ep1 : (word 407402936 0 0 0 0 0 0 0) * (word 564326955 1986575314 1264080171 1675519604 1149327936 1651859247 1511362625 1346155986) = (word 1544420084 898887594 1914815285 702068391 1335896275 2118083142 739079311 1071366522) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second13EvalProduct1
  have ep3 : (word 1839986603 0 0 0 0 0 0 0) * (word 543828365 986298123 1234505474 417509415 1609636559 1557485328 1116546777 1001833842) = (word 2062925852 168862323 393068192 834716684 342087639 549190774 901574239 1541848831) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second13EvalProduct3
  rw [Second13Evaluation0,Second13Evaluation2,ep1,ep3,Second13Evaluation1,Second13Evaluation3]
  rfl
theorem Second13HornerCell3 : (word 954188010 158387406 435341462 1372796997 1793882752 1920165150 337825646 815326066) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 0 0 0 0 0 0 0 0) = (word 954188010 158387406 435341462 1372796997 1793882752 1920165150 337825646 815326066) := by
  rw [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,mul_zero,add_zero]
theorem Second13HornerCell2 : (word 1560519664 2109145725 2070248076 1981402852 432868624 1428633378 1714172350 116800969) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 954188010 158387406 435341462 1372796997 1793882752 1920165150 337825646 815326066) = (word 2074295608 1549853027 598400072 1344792377 1247725086 925748343 1872649543 421527378) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12800246526225254905) 2074295608 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16812155380875351267) 1549853027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4308995244994323206) 598400072 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10897725085979699395) 1344792377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5717444601358341819) 1247725086 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11411508937492670111) 925748343 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-303203673808780915) 1872649543 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8697767737419015159) 421527378 2147483647).mpr (by norm_num)
theorem Second13HornerCell1 : (word 554077660 412694895 175550999 2120256333 305740424 530930464 1313954701 1173994914) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 2074295608 1549853027 598400072 1344792377 1247725086 925748343 1872649543 421527378) = (word 1819121497 811498564 1787299421 619632189 9181898 678334758 1612723054 76991917) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4210594381972133397) 1819121497 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20982741905213956881) 811498564 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (857156421471277035) 1787299421 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19650500036049347298) 619632189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5270335541616568500) 9181898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16780452038120982705) 678334758 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2664868959469775624) 1612723054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11908920624506787134) 76991917 2147483647).mpr (by norm_num)
theorem Second13HornerCell0 : (word 1105687594 40734919 977144573 1068772656 333929634 2007971752 1285178556 1761888487) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1819121497 811498564 1787299421 619632189 9181898 678334758 1612723054 76991917) = (word 325744468 1407298342 790750450 340961474 1092486081 2079755631 113928515 943771597) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1190757446890074494) 325744468 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13893978818915271397) 1407298342 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4822498752915307216) 790750450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13921081373586582846) 340961474 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-161234763341387755) 1092486081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19885952972802513839) 2079755631 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4550351175458633904) 113928515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9036006411027619810) 943771597 2147483647).mpr (by norm_num)
def Second13Value : WideExact := (word 325744468 1407298342 790750450 340961474 1092486081 2079755631 113928515 943771597)
attribute [local irreducible] horner word
def Second13Tail4 : List WideExact := []
theorem Second13Horner4 : horner Opening1Point Second13Tail4 = (word 0 0 0 0 0 0 0 0) := by rw [Second13Tail4,horner,word]; rfl
def Second13Tail3 : List WideExact := (word 954188010 158387406 435341462 1372796997 1793882752 1920165150 337825646 815326066) :: Second13Tail4
theorem Second13Horner3 : horner Opening1Point Second13Tail3 = (word 954188010 158387406 435341462 1372796997 1793882752 1920165150 337825646 815326066) := by
  rw [Second13Tail3]
  exact horner_step _ _ _ _ _ Second13Horner4 Second13HornerCell3
def Second13Tail2 : List WideExact := (word 1560519664 2109145725 2070248076 1981402852 432868624 1428633378 1714172350 116800969) :: Second13Tail3
theorem Second13Horner2 : horner Opening1Point Second13Tail2 = (word 2074295608 1549853027 598400072 1344792377 1247725086 925748343 1872649543 421527378) := by
  rw [Second13Tail2]
  exact horner_step _ _ _ _ _ Second13Horner3 Second13HornerCell2
def Second13Tail1 : List WideExact := (word 554077660 412694895 175550999 2120256333 305740424 530930464 1313954701 1173994914) :: Second13Tail2
theorem Second13Horner1 : horner Opening1Point Second13Tail1 = (word 1819121497 811498564 1787299421 619632189 9181898 678334758 1612723054 76991917) := by
  rw [Second13Tail1]
  exact horner_step _ _ _ _ _ Second13Horner2 Second13HornerCell1
def Second13Tail0 : List WideExact := (word 1105687594 40734919 977144573 1068772656 333929634 2007971752 1285178556 1761888487) :: Second13Tail1
theorem Second13Horner0 : horner Opening1Point Second13Tail0 = (word 325744468 1407298342 790750450 340961474 1092486081 2079755631 113928515 943771597) := by
  rw [Second13Tail0]
  exact horner_step _ _ _ _ _ Second13Horner1 Second13HornerCell0
theorem Second13Spine : List.ofFn Second13Coefficients = Second13Tail0 := by rfl
theorem Second13Horner : horner Opening1Point (List.ofFn Second13Coefficients) = Second13Value := by
  rw [Second13Spine,Second13Horner0,Second13Value]
attribute [local irreducible] words
theorem Second13Actual : AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point
    (AspisR1.parentIndex (pinnedQueries ⟨13,by omega⟩)) = Second13Value := by
  have hc := second_channels (words pinnedParsed pinnedQueries).final
    (⟨54177,by omega⟩ : Fin 65536) Second13Coefficients
    (Second13Fibre.trans Second13Evaluation.symm)
  change AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point ⟨54177,by omega⟩ = _
  rw [second_curve_horner _ _ _ _ hc,Second13Horner]
#print axioms Second13Selected
#print axioms Second13Packed
#print axioms Second13Decode
#print axioms Second13Fibre
#print axioms Second13X0
#print axioms Second13X1
#print axioms Second13X2
#print axioms Second13Evaluation
#print axioms Second13Horner
#print axioms Second13Actual
end AspisRefine.PinnedArithmetic
