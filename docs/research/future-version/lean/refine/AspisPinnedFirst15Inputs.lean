import AspisPinnedTree0LeafGroup02
import AspisPinnedTree1LeafGroup02
import AspisPinnedFirstFoldCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
def First15C1 : MixedLeafEncoding.C1 := ![(![627539981,1804003056,1067696636,1629253946,1347612311,406868037,728649005,1636976282,161754199,1504589032,1762963727,665955289,206082759,302870307,718976072,136212791,1957983712,450874245,138790275,626135755,2091936240,1864552310,226120464,241588297,1711532740,1701593058],⟨⟨1335389841,95916349⟩,⟨1676926112,1415955120⟩⟩),(![230241558,1996240775,1202190601,1249971833,1591567788,192497396,966548156,190470914,1392789651,1324363710,1690408105,645681041,1607900421,1330173830,602055596,1423072500,704998022,1256589991,2082292092,1368470493,885650325,434273455,1321040944,1350024231,1157155246,180079908],⟨⟨1817204240,1666064398⟩,⟨2019784259,1934060097⟩⟩),(![45929613,1888521527,1681343253,234045498,1392018166,1058024705,437799700,390193478,441550430,390721362,261837598,140744022,186989120,1413297493,463578501,1006063346,16438867,128013949,827388231,40160120,751435539,1336184584,1597719220,1590352276,1818386168,2022120198],⟨⟨1148675720,1184772436⟩,⟨1459622531,434267733⟩⟩),(![1292398186,2119401819,2016008868,1049668966,2034525076,725382068,606437714,1216581077,1152759238,60948844,1807181875,1907304757,390729095,1354535772,1811469960,1328733349,241435222,883131817,2074166104,1590955366,7774828,1394107207,209720228,409451662,1607917066,1893026667],⟨⟨324720563,1514332112⟩,⟨139382403,144308169⟩⟩)]
def First15C2 : MixedLeafEncoding.C2 := ![![⟨⟨2095121997,179884147⟩,⟨896163809,2730819⟩⟩,⟨⟨1293903907,141915885⟩,⟨218623058,1127727619⟩⟩],![⟨⟨407917043,565740084⟩,⟨1630365603,619216904⟩⟩,⟨⟨1002025398,1567173376⟩,⟨1581755733,440585814⟩⟩],![⟨⟨822821442,1013150553⟩,⟨1924271565,589490443⟩⟩,⟨⟨1918116353,497053928⟩,⟨578343887,1635378753⟩⟩],![⟨⟨1090320951,382567642⟩,⟨781259104,1427647960⟩⟩,⟨⟨1815644954,1083411868⟩,⟨898902774,344917656⟩⟩]]
theorem First15EncodeSlot0 : MixedLeafEncoding.encodeC1Slot (First15C1 0) = octets [13,128,103,37,240,230,134,107,252,193,163,63,58,113,28,97,151,238,82,80,69,80,64,24,45,77,110,43,154,70,146,97,87,44,164,9,232,52,174,89,15,177,20,105,217,171,177,39,199,146,72,12,35,111,13,18,72,180,218,42,55,113,30,8,224,117,180,116,133,203,223,26,131,197,69,8,203,18,82,37,240,105,176,124,118,207,34,111,16,83,122,13,73,88,102,14,196,234,3,102,226,63,108,101,145,110,152,79,61,145,183,5,160,220,243,99,176,194,101,84] := by rfl
theorem First15EncodeSlot1 : MixedLeafEncoding.encodeC1Slot (First15C1 1) = octets [22,53,185,13,135,55,252,118,9,249,167,71,121,14,129,74,172,101,221,94,244,70,121,11,188,90,156,57,2,91,90,11,147,72,4,83,190,47,240,78,169,148,193,100,145,79,124,38,5,157,214,95,134,215,72,79,172,163,226,35,244,92,210,84,134,106,5,42,167,10,230,74,124,65,29,124,221,51,145,81,149,243,201,52,175,124,226,25,48,124,189,78,39,188,119,80,174,201,248,68,36,205,187,10,16,86,80,108,14,32,78,99,67,118,99,120,65,106,71,115] := by rfl
theorem First15EncodeSlot2 : MixedLeafEncoding.encodeC1Slot (First15C1 2) = octets [141,212,188,2,55,141,144,112,21,67,55,100,58,64,243,13,246,130,248,82,1,45,16,63,20,75,24,26,70,225,65,23,94,134,81,26,82,239,73,23,30,83,155,15,86,149,99,8,64,58,37,11,85,53,61,84,133,165,161,27,242,78,247,59,83,214,250,0,125,86,161,7,71,241,80,49,120,203,100,2,19,255,201,44,8,143,164,79,180,66,59,95,148,217,202,94,248,94,98,108,6,27,135,120,136,102,119,68,84,49,158,70,131,18,0,87,85,102,226,25] := by rfl
theorem First15EncodeSlot3 : MixedLeafEncoding.encodeC1Slot (First15C1 3) = octets [106,110,8,77,91,129,83,126,164,218,41,120,102,173,144,62,148,99,68,121,180,115,60,43,82,129,37,36,213,141,131,72,198,181,181,68,108,1,162,3,51,104,183,107,53,41,175,113,135,13,74,23,92,147,188,80,136,214,248,107,165,220,50,79,86,2,100,14,169,133,163,52,88,67,161,123,102,13,212,94,108,162,118,0,71,99,24,83,164,19,128,12,142,188,103,24,10,222,214,95,107,75,213,112,179,215,90,19,208,223,66,90,131,206,78,8,201,247,153,8] := by rfl
theorem First15Selected0 : selectedPosition pinnedQueries 0 175893 = some 15 := by rfl
theorem First15Packed0 : packed pinnedParsed pinnedQueries 0 175893 = some (slice proofBytes 22535 480) := by
  exact packed_first_selected _ _ 0 175893 15 (by omega) First15Selected0
theorem First15Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 22535 480) = some First15C1 := by
  rw [leaf0_15Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  change MixedLeafEncoding.encodeC1Slot (First15C1 0) ++ (MixedLeafEncoding.encodeC1Slot (First15C1 1) ++ (MixedLeafEncoding.encodeC1Slot (First15C1 2) ++ (MixedLeafEncoding.encodeC1Slot (First15C1 3) ++ []))) = _
  rw [First15EncodeSlot0,First15EncodeSlot1,First15EncodeSlot2,First15EncodeSlot3]
  apply eq_from_slices 8 64 _ _ (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega) (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega)
  intro k hk
  interval_cases k
  all_goals simp only [slice,List.drop_append,List.take_append,take_octets,drop_octets,nil_octets,octets_length,List.length_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.drop_nil,List.take_succ_cons,List.take_zero,List.take_nil,List.nil_append,List.append_nil,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul] <;> rfl
theorem First15Selected1 : selectedPosition pinnedQueries 1 175893 = some 15 := by rfl
theorem First15Packed1 : packed pinnedParsed pinnedQueries 1 175893 = some (slice proofBytes 23015 128) := by
  exact packed_first_selected _ _ 1 175893 15 (by omega) First15Selected1
theorem First15Decode1 : MixedLeafDecoder.decodeC2 (slice proofBytes 23015 128) = some First15C2 := by
  rw [leaf1_15Payload]
  apply (MixedLeafDecoder.decodeC2_eq_some_iff _ _).mpr
  rfl
def First15Slot0 : Fin 29 → WideExact := ![(word 627539981 0 0 0 0 0 0 0),(word 1804003056 0 0 0 0 0 0 0),(word 1067696636 0 0 0 0 0 0 0),(word 1629253946 0 0 0 0 0 0 0),(word 1347612311 0 0 0 0 0 0 0),(word 406868037 0 0 0 0 0 0 0),(word 728649005 0 0 0 0 0 0 0),(word 1636976282 0 0 0 0 0 0 0),(word 161754199 0 0 0 0 0 0 0),(word 1504589032 0 0 0 0 0 0 0),(word 1762963727 0 0 0 0 0 0 0),(word 665955289 0 0 0 0 0 0 0),(word 206082759 0 0 0 0 0 0 0),(word 302870307 0 0 0 0 0 0 0),(word 718976072 0 0 0 0 0 0 0),(word 136212791 0 0 0 0 0 0 0),(word 1957983712 0 0 0 0 0 0 0),(word 450874245 0 0 0 0 0 0 0),(word 138790275 0 0 0 0 0 0 0),(word 626135755 0 0 0 0 0 0 0),(word 2091936240 0 0 0 0 0 0 0),(word 1864552310 0 0 0 0 0 0 0),(word 226120464 0 0 0 0 0 0 0),(word 241588297 0 0 0 0 0 0 0),(word 1711532740 0 0 0 0 0 0 0),(word 1701593058 0 0 0 0 0 0 0),(word 2095121997 179884147 896163809 2730819 0 0 0 0),(word 1293903907 141915885 218623058 1127727619 0 0 0 0),(word 1335389841 95916349 1676926112 1415955120 0 0 0 0)]
theorem First15Word0 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨175893,by omega⟩ : Fin 262144) 0)) = First15Slot0 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First15Packed0 First15Packed1 First15Decode0 First15Decode1 0]
  funext l
  fin_cases l <;> rfl
def First15Slot1 : Fin 29 → WideExact := ![(word 230241558 0 0 0 0 0 0 0),(word 1996240775 0 0 0 0 0 0 0),(word 1202190601 0 0 0 0 0 0 0),(word 1249971833 0 0 0 0 0 0 0),(word 1591567788 0 0 0 0 0 0 0),(word 192497396 0 0 0 0 0 0 0),(word 966548156 0 0 0 0 0 0 0),(word 190470914 0 0 0 0 0 0 0),(word 1392789651 0 0 0 0 0 0 0),(word 1324363710 0 0 0 0 0 0 0),(word 1690408105 0 0 0 0 0 0 0),(word 645681041 0 0 0 0 0 0 0),(word 1607900421 0 0 0 0 0 0 0),(word 1330173830 0 0 0 0 0 0 0),(word 602055596 0 0 0 0 0 0 0),(word 1423072500 0 0 0 0 0 0 0),(word 704998022 0 0 0 0 0 0 0),(word 1256589991 0 0 0 0 0 0 0),(word 2082292092 0 0 0 0 0 0 0),(word 1368470493 0 0 0 0 0 0 0),(word 885650325 0 0 0 0 0 0 0),(word 434273455 0 0 0 0 0 0 0),(word 1321040944 0 0 0 0 0 0 0),(word 1350024231 0 0 0 0 0 0 0),(word 1157155246 0 0 0 0 0 0 0),(word 180079908 0 0 0 0 0 0 0),(word 407917043 565740084 1630365603 619216904 0 0 0 0),(word 1002025398 1567173376 1581755733 440585814 0 0 0 0),(word 1817204240 1666064398 2019784259 1934060097 0 0 0 0)]
theorem First15Word1 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨175893,by omega⟩ : Fin 262144) 1)) = First15Slot1 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First15Packed0 First15Packed1 First15Decode0 First15Decode1 1]
  funext l
  fin_cases l <;> rfl
def First15Slot2 : Fin 29 → WideExact := ![(word 45929613 0 0 0 0 0 0 0),(word 1888521527 0 0 0 0 0 0 0),(word 1681343253 0 0 0 0 0 0 0),(word 234045498 0 0 0 0 0 0 0),(word 1392018166 0 0 0 0 0 0 0),(word 1058024705 0 0 0 0 0 0 0),(word 437799700 0 0 0 0 0 0 0),(word 390193478 0 0 0 0 0 0 0),(word 441550430 0 0 0 0 0 0 0),(word 390721362 0 0 0 0 0 0 0),(word 261837598 0 0 0 0 0 0 0),(word 140744022 0 0 0 0 0 0 0),(word 186989120 0 0 0 0 0 0 0),(word 1413297493 0 0 0 0 0 0 0),(word 463578501 0 0 0 0 0 0 0),(word 1006063346 0 0 0 0 0 0 0),(word 16438867 0 0 0 0 0 0 0),(word 128013949 0 0 0 0 0 0 0),(word 827388231 0 0 0 0 0 0 0),(word 40160120 0 0 0 0 0 0 0),(word 751435539 0 0 0 0 0 0 0),(word 1336184584 0 0 0 0 0 0 0),(word 1597719220 0 0 0 0 0 0 0),(word 1590352276 0 0 0 0 0 0 0),(word 1818386168 0 0 0 0 0 0 0),(word 2022120198 0 0 0 0 0 0 0),(word 822821442 1013150553 1924271565 589490443 0 0 0 0),(word 1918116353 497053928 578343887 1635378753 0 0 0 0),(word 1148675720 1184772436 1459622531 434267733 0 0 0 0)]
theorem First15Word2 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨175893,by omega⟩ : Fin 262144) 2)) = First15Slot2 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First15Packed0 First15Packed1 First15Decode0 First15Decode1 2]
  funext l
  fin_cases l <;> rfl
def First15Slot3 : Fin 29 → WideExact := ![(word 1292398186 0 0 0 0 0 0 0),(word 2119401819 0 0 0 0 0 0 0),(word 2016008868 0 0 0 0 0 0 0),(word 1049668966 0 0 0 0 0 0 0),(word 2034525076 0 0 0 0 0 0 0),(word 725382068 0 0 0 0 0 0 0),(word 606437714 0 0 0 0 0 0 0),(word 1216581077 0 0 0 0 0 0 0),(word 1152759238 0 0 0 0 0 0 0),(word 60948844 0 0 0 0 0 0 0),(word 1807181875 0 0 0 0 0 0 0),(word 1907304757 0 0 0 0 0 0 0),(word 390729095 0 0 0 0 0 0 0),(word 1354535772 0 0 0 0 0 0 0),(word 1811469960 0 0 0 0 0 0 0),(word 1328733349 0 0 0 0 0 0 0),(word 241435222 0 0 0 0 0 0 0),(word 883131817 0 0 0 0 0 0 0),(word 2074166104 0 0 0 0 0 0 0),(word 1590955366 0 0 0 0 0 0 0),(word 7774828 0 0 0 0 0 0 0),(word 1394107207 0 0 0 0 0 0 0),(word 209720228 0 0 0 0 0 0 0),(word 409451662 0 0 0 0 0 0 0),(word 1607917066 0 0 0 0 0 0 0),(word 1893026667 0 0 0 0 0 0 0),(word 1090320951 382567642 781259104 1427647960 0 0 0 0),(word 1815644954 1083411868 898902774 344917656 0 0 0 0),(word 324720563 1514332112 139382403 144308169 0 0 0 0)]
theorem First15Word3 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨175893,by omega⟩ : Fin 262144) 3)) = First15Slot3 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First15Packed0 First15Packed1 First15Decode0 First15Decode1 3]
  funext l
  fin_cases l <;> rfl
#print axioms First15Decode0
#print axioms First15Decode1
#print axioms First15Word0
#print axioms First15Word1
#print axioms First15Word2
#print axioms First15Word3
end AspisRefine.PinnedArithmetic
