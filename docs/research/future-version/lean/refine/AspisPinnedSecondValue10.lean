import AspisPinnedSecondGeometry10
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
def Second10Leaf : Fin 4 → WideExact := ![(word 119533149 328329760 889097680 1146475718 1684752490 798843395 961474460 1324105671),(word 140492709 1935181430 645833734 2086312483 776270804 797230599 815520856 1339443576),(word 1258429227 1022690211 928756068 231415241 1671927401 1078137489 927233257 1248690125),(word 1214770068 1056718785 1309626497 991951729 775378112 817254774 544558879 20475910)]
def Second10Coefficients : Fin 4 → WideExact := ![(word 1220177200 11988223 406457583 577167881 690211290 1409737476 812196863 2056920644),(word 613052044 2008999457 1287494270 1232545547 204349549 1772651417 457728665 239090837),(word 1983151722 1678719228 281930017 1641997842 856624157 1136003467 1887129853 1074799502),(word 2088176878 595718609 850996951 862873530 201402367 1383718791 541295507 368340298)]
theorem Second10Selected : selectedPosition pinnedQueries 2 912 = some 10 := by rfl
theorem Second10Packed : packed pinnedParsed pinnedQueries 2 912 = some (slice proofBytes 19047 128) := by
  exact packed_second_selected pinnedParsed pinnedQueries 912 10 Second10Selected
theorem Second10Decode : FoldedLeafCodec.decodeFolded (slice proofBytes 19047 128) = some Second10Leaf := by
  rw [leaf2_10Payload]
  apply (FoldedLeafCodec.decodeFolded_eq_some_iff _ _).mpr
  refine ⟨by rfl,?_⟩
  intro j
  fin_cases j
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
theorem Second10Fibre : (fun t => (words pinnedParsed pinnedQueries).final
    (AspisR1.childIndex (⟨912,by omega⟩ : Fin 65536) t)) = Second10Leaf :=
  selected_final_fibre _ _ _ _ _ Second10Packed Second10Decode
theorem Second10X0 : SecondFoldRestoration.x0 (K := WideExact) ⟨912,by omega⟩ = (word 1840579932 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x0
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨3648,by omega⟩) = _
  rw [SecondGeometry10X0]
  rfl
theorem Second10X1 : SecondFoldRestoration.x1 (K := WideExact) ⟨912,by omega⟩ = (word 1646254676 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x1
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨3650,by omega⟩) = _
  rw [SecondGeometry10X1]
  rfl
theorem Second10X2 : SecondFoldRestoration.x2 (K := WideExact) ⟨912,by omega⟩ = (word 343411812 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x2
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine17X ⟨1824,by omega⟩) = _
  rw [SecondGeometry10X2]
  rfl
theorem Second10Plus0 : (word 1220177200 11988223 406457583 577167881 690211290 1409737476 812196863 2056920644) + (word 343411812 0 0 0 0 0 0 0) * (word 1983151722 1678719228 281930017 1641997842 856624157 1136003467 1887129853 1074799502) = (word 130012929 1131755595 767465707 542652277 1230511647 798036997 888497658 258032800) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (681037727543117464) 130012929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (576492011938709359) 1131755595 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (96818098401618387) 767465707 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (563881454798477585) 542652277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (294174854648553774) 1230511647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (390117010450489680) 798036997 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (648062683110220499) 888497658 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (369098846575438268) 258032800 2147483647).mpr (by norm_num)
theorem Second10Product0 : (word 0 0 0 0 0 0 0 0) + (word 343411812 0 0 0 0 0 0 0) * (word 1983151722 1678719228 281930017 1641997842 856624157 1136003467 1887129853 1074799502) = (word 1057319376 1119767372 361008124 2112968043 540300357 1535783168 76300795 348595803) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (681037726322940264) 1057319376 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (576492011926721136) 1119767372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (96818097995160804) 361008124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (563881454221309704) 2112968043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (294174853958342484) 540300357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (390117009040752204) 1535783168 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (648062682298023636) 76300795 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (369098844518517624) 348595803 2147483647).mpr (by norm_num)
theorem Second10Minus0 : (word 1220177200 11988223 406457583 577167881 690211290 1409737476 812196863 2056920644) - (word 1057319376 1119767372 361008124 2112968043 540300357 1535783168 76300795 348595803) = (word 162857824 1039704498 45449459 611683485 149910933 2021437955 735896068 1708324841) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1107779149) 1039704498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1535800162) 611683485 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-126045692) 2021437955 2147483647).mpr (by norm_num)
theorem Second10Plus1 : (word 613052044 2008999457 1287494270 1232545547 204349549 1772651417 457728665 239090837) + (word 343411812 0 0 0 0 0 0 0) * (word 2088176878 595718609 850996951 862873530 201402367 1383718791 541295507 368340298) = (word 320731442 561824465 338328657 1021173860 2012554375 943099264 233011967 487402967) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (717104606063534980) 320731442 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (204576808967808965) 561824465 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (292242406236879482) 338328657 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (296320963696681907) 1021173860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (69163951996908553) 2012554375 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (475185379088410709) 943099264 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (185887271344057349) 233011967 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (126492409407890813) 487402967 2147483647).mpr (by norm_num)
theorem Second10Product1 : (word 0 0 0 0 0 0 0 0) + (word 343411812 0 0 0 0 0 0 0) * (word 2088176878 595718609 850996951 862873530 201402367 1383718791 541295507 368340298) = (word 1855163045 700308655 1198318034 1936111960 1808204826 1317931494 1922766949 248312130) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (717104605450482936) 1855163045 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (204576806958809508) 700308655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (292242404949385212) 1198318034 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (296320962464136360) 1936111960 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (69163951792559004) 1808204826 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (475185377315759292) 1317931494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (185887270886328684) 1922766949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (126492409168799976) 248312130 2147483647).mpr (by norm_num)
theorem Second10Minus1 : (word 613052044 2008999457 1287494270 1232545547 204349549 1772651417 457728665 239090837) - (word 1855163045 700308655 1198318034 1936111960 1808204826 1317931494 1922766949 248312130) = (word 905372646 1308690802 89176236 1443917234 543628370 454719923 682445363 2138262354) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1242111001) 905372646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-703566413) 1443917234 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1603855277) 543628370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1465038284) 682445363 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-9221293) 2138262354 2147483647).mpr (by norm_num)
theorem Second10Evaluation0 : (word 130012929 1131755595 767465707 542652277 1230511647 798036997 888497658 258032800) + (word 1840579932 0 0 0 0 0 0 0) * (word 320731442 561824465 338328657 1021173860 2012554375 943099264 233011967 487402967) = (word 119533149 328329760 889097680 1146475718 1684752490 798843395 961474460 1324105671) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (590331855836634873) 119533149 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1034082836717391975) 328329760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (622720937262177031) 889097680 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1879552114341629797) 1146475718 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3704267195914314147) 1684752490 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1735849580000407045) 798843395 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (428877151264543902) 961474460 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (897104120115491044) 1324105671 2147483647).mpr (by norm_num)
theorem Second10EvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 1840579932 0 0 0 0 0 0 0) * (word 320731442 561824465 338328657 1021173860 2012554375 943099264 233011967 487402967) = (word 2137003867 1344057812 121631973 603823441 454240843 806398 72976802 1066072871) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (590331855706621944) 2137003867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1034082835585636380) 1344057812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (622720936494711324) 121631973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1879552113798977520) 603823441 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3704267194683802500) 454240843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1735849579202370048) 806398 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (428877150376046244) 72976802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (897104119857458244) 1066072871 2147483647).mpr (by norm_num)
theorem Second10Evaluation1 : (word 130012929 1131755595 767465707 542652277 1230511647 798036997 888497658 258032800) - (word 2137003867 1344057812 121631973 603823441 454240843 806398 72976802 1066072871) = (word 140492709 1935181430 645833734 2086312483 776270804 797230599 815520856 1339443576) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-2006990938) 140492709 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-212302217) 1935181430 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-61171164) 2086312483 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-808040071) 1339443576 2147483647).mpr (by norm_num)
theorem Second10Evaluation2 : (word 162857824 1039704498 45449459 611683485 149910933 2021437955 735896068 1708324841) + (word 1646254676 0 0 0 0 0 0 0) * (word 905372646 1308690802 89176236 1443917234 543628370 454719923 682445363 2138262354) = (word 1258429227 1022690211 928756068 231415241 1671927401 1078137489 927233257 1248690125) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1490473952162850520) 1258429227 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2154438353270394650) 1022690211 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (146806795548528995) 928756068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2377055498841169669) 231415241 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (894950746268669053) 1671927401 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (748584801530547903) 1078137489 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1123478870689163456) 927233257 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3520124400495592145) 1248690125 2147483647).mpr (by norm_num)
theorem Second10EvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 1646254676 0 0 0 0 0 0 0) * (word 905372646 1308690802 89176236 1443917234 543628370 454719923 682445363 2138262354) = (word 1095571403 2130469360 883306609 1767215403 1522016468 1204183181 191337189 1687848931) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1490473951999992696) 1095571403 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2154438352230690152) 2130469360 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (146806795503079536) 883306609 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2377055498229486184) 1767215403 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (894950746118758120) 1522016468 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (748584799509109948) 1204183181 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1123478869953267388) 191337189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3520124398787267304) 1687848931 2147483647).mpr (by norm_num)
theorem Second10Evaluation3 : (word 162857824 1039704498 45449459 611683485 149910933 2021437955 735896068 1708324841) - (word 1095571403 2130469360 883306609 1767215403 1522016468 1204183181 191337189 1687848931) = (word 1214770068 1056718785 1309626497 991951729 775378112 817254774 544558879 20475910) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-932713579) 1214770068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1090764862) 1056718785 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-837857150) 1309626497 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1155531918) 991951729 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1372105535) 775378112 2147483647).mpr (by norm_num)
theorem Second10Evaluation : AspisV5FriConcreteEncoderCommutation.radix4Evaluate
    (SecondFoldRestoration.x0 ⟨912,by omega⟩) (SecondFoldRestoration.x1 ⟨912,by omega⟩)
    (SecondFoldRestoration.x2 ⟨912,by omega⟩) Second10Coefficients = Second10Leaf := by
  rw [Second10X0,Second10X1,Second10X2]
  unfold Second10Coefficients
  rw [radix4_evaluate_normalized]
  rw [Second10Plus0,Second10Plus1]
  have p0 : (word 343411812 0 0 0 0 0 0 0) * (word 1983151722 1678719228 281930017 1641997842 856624157 1136003467 1887129853 1074799502) = (word 1057319376 1119767372 361008124 2112968043 540300357 1535783168 76300795 348595803) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second10Product0
  have p1 : (word 343411812 0 0 0 0 0 0 0) * (word 2088176878 595718609 850996951 862873530 201402367 1383718791 541295507 368340298) = (word 1855163045 700308655 1198318034 1936111960 1808204826 1317931494 1922766949 248312130) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second10Product1
  rw [p0,p1,Second10Minus0,Second10Minus1]
  have ep1 : (word 1840579932 0 0 0 0 0 0 0) * (word 320731442 561824465 338328657 1021173860 2012554375 943099264 233011967 487402967) = (word 2137003867 1344057812 121631973 603823441 454240843 806398 72976802 1066072871) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second10EvalProduct1
  have ep3 : (word 1646254676 0 0 0 0 0 0 0) * (word 905372646 1308690802 89176236 1443917234 543628370 454719923 682445363 2138262354) = (word 1095571403 2130469360 883306609 1767215403 1522016468 1204183181 191337189 1687848931) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second10EvalProduct3
  rw [Second10Evaluation0,Second10Evaluation2,ep1,ep3,Second10Evaluation1,Second10Evaluation3]
  rfl
theorem Second10HornerCell3 : (word 2088176878 595718609 850996951 862873530 201402367 1383718791 541295507 368340298) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 0 0 0 0 0 0 0 0) = (word 2088176878 595718609 850996951 862873530 201402367 1383718791 541295507 368340298) := by
  rw [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,mul_zero,add_zero]
theorem Second10HornerCell2 : (word 1983151722 1678719228 281930017 1641997842 856624157 1136003467 1887129853 1074799502) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 2088176878 595718609 850996951 862873530 201402367 1383718791 541295507 368340298) = (word 412439867 1952730656 1078481730 250158307 834421344 2048463516 1040801853 386638025) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6764786208777697365) 412439867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9580634182895914512) 1952730656 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-659610965581028194) 1078481730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9376541033349302297) 250158307 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3531734060080382666) 834421344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13779659934937559858) 2048463516 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1661698651391151104) 1040801853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9106006712993550095) 386638025 2147483647).mpr (by norm_num)
theorem Second10HornerCell1 : (word 613052044 2008999457 1287494270 1232545547 204349549 1772651417 457728665 239090837) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 412439867 1952730656 1078481730 250158307 834421344 2048463516 1040801853 386638025) = (word 199434997 377964438 294845977 1290794189 1812329799 342674989 1890604582 1472571457) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11441511954385733639) 199434997 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18382655761832388488) 377964438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2385895777956541123) 294845977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11885773633928983680) 1290794189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1645367445571961029) 1812329799 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15819396463724149664) 342674989 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2124162599768200342) 1890604582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9195274714477317371) 1472571457 2147483647).mpr (by norm_num)
theorem Second10HornerCell0 : (word 1220177200 11988223 406457583 577167881 690211290 1409737476 812196863 2056920644) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 199434997 377964438 294845977 1290794189 1812329799 342674989 1890604582 1472571457) = (word 73850973 1512786475 1354976546 978061208 1162880606 93818781 106879124 1161687966) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7078116281658119454) 73850973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20056517393474464139) 1512786475 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4682327083618583427) 1354976546 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18690673684133629492) 978061208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6873201743852392572) 1162880606 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11091855400951820330) 93818781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2340373548858179044) 106879124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7868041657526789942) 1161687966 2147483647).mpr (by norm_num)
def Second10Value : WideExact := (word 73850973 1512786475 1354976546 978061208 1162880606 93818781 106879124 1161687966)
attribute [local irreducible] horner word
def Second10Tail4 : List WideExact := []
theorem Second10Horner4 : horner Opening1Point Second10Tail4 = (word 0 0 0 0 0 0 0 0) := by rw [Second10Tail4,horner,word]; rfl
def Second10Tail3 : List WideExact := (word 2088176878 595718609 850996951 862873530 201402367 1383718791 541295507 368340298) :: Second10Tail4
theorem Second10Horner3 : horner Opening1Point Second10Tail3 = (word 2088176878 595718609 850996951 862873530 201402367 1383718791 541295507 368340298) := by
  rw [Second10Tail3]
  exact horner_step _ _ _ _ _ Second10Horner4 Second10HornerCell3
def Second10Tail2 : List WideExact := (word 1983151722 1678719228 281930017 1641997842 856624157 1136003467 1887129853 1074799502) :: Second10Tail3
theorem Second10Horner2 : horner Opening1Point Second10Tail2 = (word 412439867 1952730656 1078481730 250158307 834421344 2048463516 1040801853 386638025) := by
  rw [Second10Tail2]
  exact horner_step _ _ _ _ _ Second10Horner3 Second10HornerCell2
def Second10Tail1 : List WideExact := (word 613052044 2008999457 1287494270 1232545547 204349549 1772651417 457728665 239090837) :: Second10Tail2
theorem Second10Horner1 : horner Opening1Point Second10Tail1 = (word 199434997 377964438 294845977 1290794189 1812329799 342674989 1890604582 1472571457) := by
  rw [Second10Tail1]
  exact horner_step _ _ _ _ _ Second10Horner2 Second10HornerCell1
def Second10Tail0 : List WideExact := (word 1220177200 11988223 406457583 577167881 690211290 1409737476 812196863 2056920644) :: Second10Tail1
theorem Second10Horner0 : horner Opening1Point Second10Tail0 = (word 73850973 1512786475 1354976546 978061208 1162880606 93818781 106879124 1161687966) := by
  rw [Second10Tail0]
  exact horner_step _ _ _ _ _ Second10Horner1 Second10HornerCell0
theorem Second10Spine : List.ofFn Second10Coefficients = Second10Tail0 := by rfl
theorem Second10Horner : horner Opening1Point (List.ofFn Second10Coefficients) = Second10Value := by
  rw [Second10Spine,Second10Horner0,Second10Value]
attribute [local irreducible] words
theorem Second10Actual : AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point
    (AspisR1.parentIndex (pinnedQueries ⟨10,by omega⟩)) = Second10Value := by
  have hc := second_channels (words pinnedParsed pinnedQueries).final
    (⟨912,by omega⟩ : Fin 65536) Second10Coefficients
    (Second10Fibre.trans Second10Evaluation.symm)
  change AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point ⟨912,by omega⟩ = _
  rw [second_curve_horner _ _ _ _ hc,Second10Horner]
#print axioms Second10Selected
#print axioms Second10Packed
#print axioms Second10Decode
#print axioms Second10Fibre
#print axioms Second10X0
#print axioms Second10X1
#print axioms Second10X2
#print axioms Second10Evaluation
#print axioms Second10Horner
#print axioms Second10Actual
end AspisRefine.PinnedArithmetic
