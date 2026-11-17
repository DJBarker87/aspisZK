import AspisPinnedTree0LeafGroup01
import AspisPinnedTree1LeafGroup01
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
def First05C1 : MixedLeafEncoding.C1 := ![(![1156835774,1142904177,1101240727,1808985432,1141514301,864450934,1397279497,1461888695,1606828372,2118207596,1492791873,77463720,1565980171,133014768,533203834,1760471597,217336054,32063236,1704554893,789396116,1657905827,1335154022,533831987,881873324,854564091,2106671933],⟨⟨756712139,337560277⟩,⟨562533156,1980139316⟩⟩),(![956508122,1654198825,452187806,1334453124,873592921,604120584,2120945090,1292788191,1274995104,1474796081,64114309,1056029453,608019463,359904804,1739217648,923867447,1082773250,1175221063,704044393,549429705,1046834827,1974835860,488102391,1843984032,1173636728,425896102],⟨⟨557416045,1787829031⟩,⟨1546381928,1434175550⟩⟩),(![747997668,1458336142,1025037882,1603919705,2123908758,1742712456,202896732,921574209,126050292,818354128,1064672995,206000125,491824525,616930564,2073044670,1607576300,1913307674,423564037,496114706,264186950,6577991,1276642855,1617586774,162046065,303987054,1225283035],⟨⟨1107803906,251096270⟩,⟨1502632877,1506910259⟩⟩),(![539384834,937347304,74136256,1411306613,237773185,32659699,620273812,190499404,489845640,1713499899,1668723524,2089398972,1005978198,2005807672,2114483383,1099572358,762597697,1084484403,574965901,1605363419,1201991655,202384476,345833465,718201576,1236510693,575037860],⟨⟨1140765513,579755738⟩,⟨943198924,370702440⟩⟩)]
def First05C2 : MixedLeafEncoding.C2 := ![![⟨⟨1556009632,1536436282⟩,⟨45033511,2127041667⟩⟩,⟨⟨349930879,1941728663⟩,⟨702096769,1470432838⟩⟩],![⟨⟨1211365536,239754328⟩,⟨1292293433,111708112⟩⟩,⟨⟨1629790841,430807481⟩,⟨1415723807,1716050530⟩⟩],![⟨⟨605280762,2108449078⟩,⟨1397235234,683576180⟩⟩,⟨⟨943808894,1017880814⟩,⟨1382139927,1907039775⟩⟩],![⟨⟨1029946699,2095474265⟩,⟨1854946689,1748696271⟩⟩,⟨⟨1112870911,1026318092⟩,⟨730589843,1013862668⟩⟩]]
theorem First05EncodeSlot0 : MixedLeafEncoding.encodeC1Slot (First05C1 0) = octets [190,233,243,68,113,85,31,68,151,153,163,65,88,237,210,107,61,32,10,68,118,121,134,51,9,203,72,83,183,166,34,87,84,65,198,95,108,72,65,126,65,50,250,88,168,0,158,4,11,246,86,93,240,164,237,7,122,11,200,31,45,170,238,104,246,72,244,12,4,63,233,1,141,113,153,101,148,58,13,47,163,162,209,98,102,213,148,79,51,161,209,31,172,81,144,52,251,156,239,50,61,67,145,125,203,130,26,45,213,194,30,20,36,147,135,33,52,135,6,118] := by rfl
theorem First05EncodeSlot1 : MixedLeafEncoding.encodeC1Slot (First05C1 1) = octets [218,39,3,57,41,18,153,98,158,214,243,26,132,35,138,79,89,248,17,52,8,38,2,36,194,13,107,126,223,97,14,77,160,225,254,75,49,154,231,87,133,78,210,3,13,187,241,62,7,164,61,36,36,182,115,21,240,90,170,103,55,25,17,55,2,207,137,64,71,115,12,70,105,221,246,41,201,161,191,32,139,110,101,62,148,154,181,117,247,217,23,29,160,246,232,109,120,70,244,69,166,168,98,25,109,126,57,33,39,27,144,106,104,234,43,92,62,200,123,85] := by rfl
theorem First05EncodeSlot2 : MixedLeafEncoding.encodeC1Slot (First05C1 2) = octets [228,137,149,44,142,113,236,86,58,214,24,61,89,223,153,95,150,70,152,126,136,174,223,103,92,245,23,12,65,27,238,54,244,95,131,7,208,23,199,48,227,158,117,63,253,79,71,12,141,165,80,29,4,157,197,36,190,38,144,123,236,170,209,95,26,194,10,114,5,19,63,25,18,28,146,29,70,44,191,15,71,95,100,0,39,6,24,76,86,106,106,96,113,160,168,9,110,121,30,18,219,85,8,73,2,191,7,66,206,108,247,14,173,91,144,89,51,160,209,89] := by rfl
theorem First05EncodeSlot3 : MixedLeafEncoding.encodeC1Slot (First05C1 3) = octets [2,92,38,32,232,200,222,55,192,58,107,4,117,212,30,84,129,33,44,14,243,88,242,1,148,160,248,36,76,202,90,11,136,115,50,29,251,238,33,102,68,179,118,99,188,178,137,124,86,2,246,59,56,50,142,119,183,116,8,126,134,36,138,65,65,81,116,45,51,235,163,64,141,72,69,34,219,230,175,95,231,239,164,71,92,36,16,12,249,255,156,20,232,226,206,42,229,167,179,73,164,97,70,34,73,179,254,67,218,94,142,34,204,18,56,56,104,120,24,22] := by rfl
theorem First05Selected0 : selectedPosition pinnedQueries 0 79656 = some 5 := by rfl
theorem First05Packed0 : packed pinnedParsed pinnedQueries 0 79656 = some (slice proofBytes 14215 480) := by
  exact packed_first_selected _ _ 0 79656 5 (by omega) First05Selected0
theorem First05Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 14215 480) = some First05C1 := by
  rw [leaf0_5Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  change MixedLeafEncoding.encodeC1Slot (First05C1 0) ++ (MixedLeafEncoding.encodeC1Slot (First05C1 1) ++ (MixedLeafEncoding.encodeC1Slot (First05C1 2) ++ (MixedLeafEncoding.encodeC1Slot (First05C1 3) ++ []))) = _
  rw [First05EncodeSlot0,First05EncodeSlot1,First05EncodeSlot2,First05EncodeSlot3]
  apply eq_from_slices 8 64 _ _ (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega) (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega)
  intro k hk
  interval_cases k
  all_goals simp only [slice,List.drop_append,List.take_append,take_octets,drop_octets,nil_octets,octets_length,List.length_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.drop_nil,List.take_succ_cons,List.take_zero,List.take_nil,List.nil_append,List.append_nil,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul] <;> rfl
theorem First05Selected1 : selectedPosition pinnedQueries 1 79656 = some 5 := by rfl
theorem First05Packed1 : packed pinnedParsed pinnedQueries 1 79656 = some (slice proofBytes 14695 128) := by
  exact packed_first_selected _ _ 1 79656 5 (by omega) First05Selected1
theorem First05Decode1 : MixedLeafDecoder.decodeC2 (slice proofBytes 14695 128) = some First05C2 := by
  rw [leaf1_5Payload]
  apply (MixedLeafDecoder.decodeC2_eq_some_iff _ _).mpr
  rfl
def First05Slot0 : Fin 29 → WideExact := ![(word 1156835774 0 0 0 0 0 0 0),(word 1142904177 0 0 0 0 0 0 0),(word 1101240727 0 0 0 0 0 0 0),(word 1808985432 0 0 0 0 0 0 0),(word 1141514301 0 0 0 0 0 0 0),(word 864450934 0 0 0 0 0 0 0),(word 1397279497 0 0 0 0 0 0 0),(word 1461888695 0 0 0 0 0 0 0),(word 1606828372 0 0 0 0 0 0 0),(word 2118207596 0 0 0 0 0 0 0),(word 1492791873 0 0 0 0 0 0 0),(word 77463720 0 0 0 0 0 0 0),(word 1565980171 0 0 0 0 0 0 0),(word 133014768 0 0 0 0 0 0 0),(word 533203834 0 0 0 0 0 0 0),(word 1760471597 0 0 0 0 0 0 0),(word 217336054 0 0 0 0 0 0 0),(word 32063236 0 0 0 0 0 0 0),(word 1704554893 0 0 0 0 0 0 0),(word 789396116 0 0 0 0 0 0 0),(word 1657905827 0 0 0 0 0 0 0),(word 1335154022 0 0 0 0 0 0 0),(word 533831987 0 0 0 0 0 0 0),(word 881873324 0 0 0 0 0 0 0),(word 854564091 0 0 0 0 0 0 0),(word 2106671933 0 0 0 0 0 0 0),(word 1556009632 1536436282 45033511 2127041667 0 0 0 0),(word 349930879 1941728663 702096769 1470432838 0 0 0 0),(word 756712139 337560277 562533156 1980139316 0 0 0 0)]
theorem First05Word0 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨79656,by omega⟩ : Fin 262144) 0)) = First05Slot0 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First05Packed0 First05Packed1 First05Decode0 First05Decode1 0]
  funext l
  fin_cases l <;> rfl
def First05Slot1 : Fin 29 → WideExact := ![(word 956508122 0 0 0 0 0 0 0),(word 1654198825 0 0 0 0 0 0 0),(word 452187806 0 0 0 0 0 0 0),(word 1334453124 0 0 0 0 0 0 0),(word 873592921 0 0 0 0 0 0 0),(word 604120584 0 0 0 0 0 0 0),(word 2120945090 0 0 0 0 0 0 0),(word 1292788191 0 0 0 0 0 0 0),(word 1274995104 0 0 0 0 0 0 0),(word 1474796081 0 0 0 0 0 0 0),(word 64114309 0 0 0 0 0 0 0),(word 1056029453 0 0 0 0 0 0 0),(word 608019463 0 0 0 0 0 0 0),(word 359904804 0 0 0 0 0 0 0),(word 1739217648 0 0 0 0 0 0 0),(word 923867447 0 0 0 0 0 0 0),(word 1082773250 0 0 0 0 0 0 0),(word 1175221063 0 0 0 0 0 0 0),(word 704044393 0 0 0 0 0 0 0),(word 549429705 0 0 0 0 0 0 0),(word 1046834827 0 0 0 0 0 0 0),(word 1974835860 0 0 0 0 0 0 0),(word 488102391 0 0 0 0 0 0 0),(word 1843984032 0 0 0 0 0 0 0),(word 1173636728 0 0 0 0 0 0 0),(word 425896102 0 0 0 0 0 0 0),(word 1211365536 239754328 1292293433 111708112 0 0 0 0),(word 1629790841 430807481 1415723807 1716050530 0 0 0 0),(word 557416045 1787829031 1546381928 1434175550 0 0 0 0)]
theorem First05Word1 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨79656,by omega⟩ : Fin 262144) 1)) = First05Slot1 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First05Packed0 First05Packed1 First05Decode0 First05Decode1 1]
  funext l
  fin_cases l <;> rfl
def First05Slot2 : Fin 29 → WideExact := ![(word 747997668 0 0 0 0 0 0 0),(word 1458336142 0 0 0 0 0 0 0),(word 1025037882 0 0 0 0 0 0 0),(word 1603919705 0 0 0 0 0 0 0),(word 2123908758 0 0 0 0 0 0 0),(word 1742712456 0 0 0 0 0 0 0),(word 202896732 0 0 0 0 0 0 0),(word 921574209 0 0 0 0 0 0 0),(word 126050292 0 0 0 0 0 0 0),(word 818354128 0 0 0 0 0 0 0),(word 1064672995 0 0 0 0 0 0 0),(word 206000125 0 0 0 0 0 0 0),(word 491824525 0 0 0 0 0 0 0),(word 616930564 0 0 0 0 0 0 0),(word 2073044670 0 0 0 0 0 0 0),(word 1607576300 0 0 0 0 0 0 0),(word 1913307674 0 0 0 0 0 0 0),(word 423564037 0 0 0 0 0 0 0),(word 496114706 0 0 0 0 0 0 0),(word 264186950 0 0 0 0 0 0 0),(word 6577991 0 0 0 0 0 0 0),(word 1276642855 0 0 0 0 0 0 0),(word 1617586774 0 0 0 0 0 0 0),(word 162046065 0 0 0 0 0 0 0),(word 303987054 0 0 0 0 0 0 0),(word 1225283035 0 0 0 0 0 0 0),(word 605280762 2108449078 1397235234 683576180 0 0 0 0),(word 943808894 1017880814 1382139927 1907039775 0 0 0 0),(word 1107803906 251096270 1502632877 1506910259 0 0 0 0)]
theorem First05Word2 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨79656,by omega⟩ : Fin 262144) 2)) = First05Slot2 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First05Packed0 First05Packed1 First05Decode0 First05Decode1 2]
  funext l
  fin_cases l <;> rfl
def First05Slot3 : Fin 29 → WideExact := ![(word 539384834 0 0 0 0 0 0 0),(word 937347304 0 0 0 0 0 0 0),(word 74136256 0 0 0 0 0 0 0),(word 1411306613 0 0 0 0 0 0 0),(word 237773185 0 0 0 0 0 0 0),(word 32659699 0 0 0 0 0 0 0),(word 620273812 0 0 0 0 0 0 0),(word 190499404 0 0 0 0 0 0 0),(word 489845640 0 0 0 0 0 0 0),(word 1713499899 0 0 0 0 0 0 0),(word 1668723524 0 0 0 0 0 0 0),(word 2089398972 0 0 0 0 0 0 0),(word 1005978198 0 0 0 0 0 0 0),(word 2005807672 0 0 0 0 0 0 0),(word 2114483383 0 0 0 0 0 0 0),(word 1099572358 0 0 0 0 0 0 0),(word 762597697 0 0 0 0 0 0 0),(word 1084484403 0 0 0 0 0 0 0),(word 574965901 0 0 0 0 0 0 0),(word 1605363419 0 0 0 0 0 0 0),(word 1201991655 0 0 0 0 0 0 0),(word 202384476 0 0 0 0 0 0 0),(word 345833465 0 0 0 0 0 0 0),(word 718201576 0 0 0 0 0 0 0),(word 1236510693 0 0 0 0 0 0 0),(word 575037860 0 0 0 0 0 0 0),(word 1029946699 2095474265 1854946689 1748696271 0 0 0 0),(word 1112870911 1026318092 730589843 1013862668 0 0 0 0),(word 1140765513 579755738 943198924 370702440 0 0 0 0)]
theorem First05Word3 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨79656,by omega⟩ : Fin 262144) 3)) = First05Slot3 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First05Packed0 First05Packed1 First05Decode0 First05Decode1 3]
  funext l
  fin_cases l <;> rfl
#print axioms First05Decode0
#print axioms First05Decode1
#print axioms First05Word0
#print axioms First05Word1
#print axioms First05Word2
#print axioms First05Word3
end AspisRefine.PinnedArithmetic
