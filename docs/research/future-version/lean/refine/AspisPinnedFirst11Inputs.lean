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
def First11C1 : MixedLeafEncoding.C1 := ![(![1695471091,307793975,1757941454,298425506,343567622,45365836,665912382,843419000,1082690615,1335940933,2136770626,859999694,2072103317,1298110315,1903679007,758942315,279589149,1056044272,286879869,2109562501,1826262622,1779896681,1924706130,1381624216,1519598621,123773767],⟨⟨1192939350,165381761⟩,⟨488283393,990797268⟩⟩),(![1999389388,1713621767,1215196068,651165340,1492360517,2066736046,1765387255,1147303110,1491155993,297225137,1707843327,545853461,269792098,870075018,592660747,1285545782,1675221239,447580154,1454813972,219639584,723821769,2056554728,2030436332,597038449,1302578103,1719134069],⟨⟨1894133480,55139246⟩,⟨1040742727,136123578⟩⟩),(![1562403868,747454328,2037379575,1149629073,217286019,41319367,1605481909,1409772144,873012449,4969673,691985321,704621444,1120380317,857557285,1914368270,1687546217,2119459358,2067647978,1302912064,846092866,1244021853,311004011,1550542046,1929459757,312586779,159880611],⟨⟨201273111,404418621⟩,⟨950302395,103846119⟩⟩),(![1483882925,1699448269,768259581,1923189999,1108569047,2062587598,302160746,1798277829,1864300,56753446,1922216327,1283486059,1748892463,563064536,1704917587,1944865004,1865734898,1284398442,169733586,408817408,1824955129,1024079105,1080661352,1150349853,2014567534,2018929085],⟨⟨1504912113,881536370⟩,⟨2055303202,797301946⟩⟩)]
def First11C2 : MixedLeafEncoding.C2 := ![![⟨⟨1264920761,2118187251⟩,⟨1871395864,661219061⟩⟩,⟨⟨287192600,864210136⟩,⟨717092378,1895887918⟩⟩],![⟨⟨268093878,475270519⟩,⟨564270804,1432810087⟩⟩,⟨⟨1101362855,1349754458⟩,⟨1859875488,978115330⟩⟩],![⟨⟨250516952,1249886960⟩,⟨2058593555,1130665343⟩⟩,⟨⟨1550657105,797551058⟩,⟨724770614,1607804148⟩⟩],![⟨⟨200909051,1320764799⟩,⟨1082332203,438156014⟩⟩,⟨⟨1436042106,1049639648⟩,⟨1458641489,1516813744⟩⟩]]
theorem First11EncodeSlot0 : MixedLeafEncoding.encodeC1Slot (First11C1 0) = octets [243,213,14,101,55,144,88,18,206,14,200,104,162,156,201,17,6,109,122,20,76,58,180,2,62,4,177,39,120,141,69,50,55,140,136,64,69,215,160,79,66,136,92,127,206,141,66,51,149,201,129,123,107,151,95,77,31,214,119,113,107,138,60,45,29,49,170,16,240,244,241,62,125,112,25,17,133,94,189,125,94,142,218,108,105,17,23,106,82,175,184,114,152,233,89,82,29,60,147,90,71,163,96,7,86,207,26,71,129,134,219,9,1,157,26,29,212,93,14,59] := by rfl
theorem First11EncodeSlot1 : MixedLeafEncoding.encodeC1Slot (First11C1 1) = octets [204,66,44,119,7,203,35,102,164,107,110,72,156,254,207,38,69,157,243,88,174,227,47,123,247,171,57,105,198,116,98,68,25,60,225,88,177,75,183,17,255,158,203,101,21,16,137,32,98,179,20,16,138,74,220,51,11,73,83,35,54,223,159,76,247,216,217,99,250,135,173,26,20,179,182,86,32,111,23,13,201,164,36,43,232,136,148,122,236,255,5,121,113,21,150,35,183,195,163,77,117,231,119,102,232,46,230,112,174,91,73,3,71,121,8,62,186,20,29,8] := by rfl
theorem First11EncodeSlot2 : MixedLeafEncoding.encodeC1Slot (First11C1 2) = octets [28,100,32,93,120,63,141,44,247,241,111,121,145,242,133,68,131,133,243,12,199,123,118,2,181,181,177,95,112,106,7,84,225,28,9,52,201,212,75,0,169,219,62,41,132,171,255,41,157,165,199,66,37,73,29,51,14,241,26,114,105,233,149,100,30,98,84,126,234,205,61,123,64,220,168,77,66,90,110,50,93,68,38,74,107,139,137,18,222,100,107,92,45,56,1,115,27,178,161,18,163,149,135,9,23,47,255,11,61,240,26,24,187,118,164,56,231,144,48,6] := by rfl
theorem First11EncodeSlot3 : MixedLeafEncoding.encodeC1Slot (First11C1 3) = octets [173,65,114,88,205,133,75,101,253,181,202,45,239,140,161,114,215,107,19,66,206,150,240,122,106,155,2,18,197,138,47,107,108,114,28,0,38,253,97,3,135,177,146,114,107,113,128,76,47,251,61,104,216,174,143,33,83,250,158,101,236,72,236,115,242,218,52,111,106,93,142,76,210,237,29,10,0,15,94,24,249,154,198,108,1,53,10,61,104,149,105,64,29,242,144,68,110,220,19,120,189,105,86,120,241,34,179,89,114,45,139,52,34,112,129,122,186,220,133,47] := by rfl
theorem First11Selected0 : selectedPosition pinnedQueries 0 126201 = some 11 := by rfl
theorem First11Packed0 : packed pinnedParsed pinnedQueries 0 126201 = some (slice proofBytes 19207 480) := by
  exact packed_first_selected _ _ 0 126201 11 (by omega) First11Selected0
theorem First11Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 19207 480) = some First11C1 := by
  rw [leaf0_11Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  change MixedLeafEncoding.encodeC1Slot (First11C1 0) ++ (MixedLeafEncoding.encodeC1Slot (First11C1 1) ++ (MixedLeafEncoding.encodeC1Slot (First11C1 2) ++ (MixedLeafEncoding.encodeC1Slot (First11C1 3) ++ []))) = _
  rw [First11EncodeSlot0,First11EncodeSlot1,First11EncodeSlot2,First11EncodeSlot3]
  apply eq_from_slices 8 64 _ _ (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega) (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega)
  intro k hk
  interval_cases k
  all_goals simp only [slice,List.drop_append,List.take_append,take_octets,drop_octets,nil_octets,octets_length,List.length_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.drop_nil,List.take_succ_cons,List.take_zero,List.take_nil,List.nil_append,List.append_nil,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul] <;> rfl
theorem First11Selected1 : selectedPosition pinnedQueries 1 126201 = some 11 := by rfl
theorem First11Packed1 : packed pinnedParsed pinnedQueries 1 126201 = some (slice proofBytes 19687 128) := by
  exact packed_first_selected _ _ 1 126201 11 (by omega) First11Selected1
theorem First11Decode1 : MixedLeafDecoder.decodeC2 (slice proofBytes 19687 128) = some First11C2 := by
  rw [leaf1_11Payload]
  apply (MixedLeafDecoder.decodeC2_eq_some_iff _ _).mpr
  rfl
def First11Slot0 : Fin 29 → WideExact := ![(word 1695471091 0 0 0 0 0 0 0),(word 307793975 0 0 0 0 0 0 0),(word 1757941454 0 0 0 0 0 0 0),(word 298425506 0 0 0 0 0 0 0),(word 343567622 0 0 0 0 0 0 0),(word 45365836 0 0 0 0 0 0 0),(word 665912382 0 0 0 0 0 0 0),(word 843419000 0 0 0 0 0 0 0),(word 1082690615 0 0 0 0 0 0 0),(word 1335940933 0 0 0 0 0 0 0),(word 2136770626 0 0 0 0 0 0 0),(word 859999694 0 0 0 0 0 0 0),(word 2072103317 0 0 0 0 0 0 0),(word 1298110315 0 0 0 0 0 0 0),(word 1903679007 0 0 0 0 0 0 0),(word 758942315 0 0 0 0 0 0 0),(word 279589149 0 0 0 0 0 0 0),(word 1056044272 0 0 0 0 0 0 0),(word 286879869 0 0 0 0 0 0 0),(word 2109562501 0 0 0 0 0 0 0),(word 1826262622 0 0 0 0 0 0 0),(word 1779896681 0 0 0 0 0 0 0),(word 1924706130 0 0 0 0 0 0 0),(word 1381624216 0 0 0 0 0 0 0),(word 1519598621 0 0 0 0 0 0 0),(word 123773767 0 0 0 0 0 0 0),(word 1264920761 2118187251 1871395864 661219061 0 0 0 0),(word 287192600 864210136 717092378 1895887918 0 0 0 0),(word 1192939350 165381761 488283393 990797268 0 0 0 0)]
theorem First11Word0 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨126201,by omega⟩ : Fin 262144) 0)) = First11Slot0 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First11Packed0 First11Packed1 First11Decode0 First11Decode1 0]
  funext l
  fin_cases l <;> rfl
def First11Slot1 : Fin 29 → WideExact := ![(word 1999389388 0 0 0 0 0 0 0),(word 1713621767 0 0 0 0 0 0 0),(word 1215196068 0 0 0 0 0 0 0),(word 651165340 0 0 0 0 0 0 0),(word 1492360517 0 0 0 0 0 0 0),(word 2066736046 0 0 0 0 0 0 0),(word 1765387255 0 0 0 0 0 0 0),(word 1147303110 0 0 0 0 0 0 0),(word 1491155993 0 0 0 0 0 0 0),(word 297225137 0 0 0 0 0 0 0),(word 1707843327 0 0 0 0 0 0 0),(word 545853461 0 0 0 0 0 0 0),(word 269792098 0 0 0 0 0 0 0),(word 870075018 0 0 0 0 0 0 0),(word 592660747 0 0 0 0 0 0 0),(word 1285545782 0 0 0 0 0 0 0),(word 1675221239 0 0 0 0 0 0 0),(word 447580154 0 0 0 0 0 0 0),(word 1454813972 0 0 0 0 0 0 0),(word 219639584 0 0 0 0 0 0 0),(word 723821769 0 0 0 0 0 0 0),(word 2056554728 0 0 0 0 0 0 0),(word 2030436332 0 0 0 0 0 0 0),(word 597038449 0 0 0 0 0 0 0),(word 1302578103 0 0 0 0 0 0 0),(word 1719134069 0 0 0 0 0 0 0),(word 268093878 475270519 564270804 1432810087 0 0 0 0),(word 1101362855 1349754458 1859875488 978115330 0 0 0 0),(word 1894133480 55139246 1040742727 136123578 0 0 0 0)]
theorem First11Word1 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨126201,by omega⟩ : Fin 262144) 1)) = First11Slot1 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First11Packed0 First11Packed1 First11Decode0 First11Decode1 1]
  funext l
  fin_cases l <;> rfl
def First11Slot2 : Fin 29 → WideExact := ![(word 1562403868 0 0 0 0 0 0 0),(word 747454328 0 0 0 0 0 0 0),(word 2037379575 0 0 0 0 0 0 0),(word 1149629073 0 0 0 0 0 0 0),(word 217286019 0 0 0 0 0 0 0),(word 41319367 0 0 0 0 0 0 0),(word 1605481909 0 0 0 0 0 0 0),(word 1409772144 0 0 0 0 0 0 0),(word 873012449 0 0 0 0 0 0 0),(word 4969673 0 0 0 0 0 0 0),(word 691985321 0 0 0 0 0 0 0),(word 704621444 0 0 0 0 0 0 0),(word 1120380317 0 0 0 0 0 0 0),(word 857557285 0 0 0 0 0 0 0),(word 1914368270 0 0 0 0 0 0 0),(word 1687546217 0 0 0 0 0 0 0),(word 2119459358 0 0 0 0 0 0 0),(word 2067647978 0 0 0 0 0 0 0),(word 1302912064 0 0 0 0 0 0 0),(word 846092866 0 0 0 0 0 0 0),(word 1244021853 0 0 0 0 0 0 0),(word 311004011 0 0 0 0 0 0 0),(word 1550542046 0 0 0 0 0 0 0),(word 1929459757 0 0 0 0 0 0 0),(word 312586779 0 0 0 0 0 0 0),(word 159880611 0 0 0 0 0 0 0),(word 250516952 1249886960 2058593555 1130665343 0 0 0 0),(word 1550657105 797551058 724770614 1607804148 0 0 0 0),(word 201273111 404418621 950302395 103846119 0 0 0 0)]
theorem First11Word2 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨126201,by omega⟩ : Fin 262144) 2)) = First11Slot2 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First11Packed0 First11Packed1 First11Decode0 First11Decode1 2]
  funext l
  fin_cases l <;> rfl
def First11Slot3 : Fin 29 → WideExact := ![(word 1483882925 0 0 0 0 0 0 0),(word 1699448269 0 0 0 0 0 0 0),(word 768259581 0 0 0 0 0 0 0),(word 1923189999 0 0 0 0 0 0 0),(word 1108569047 0 0 0 0 0 0 0),(word 2062587598 0 0 0 0 0 0 0),(word 302160746 0 0 0 0 0 0 0),(word 1798277829 0 0 0 0 0 0 0),(word 1864300 0 0 0 0 0 0 0),(word 56753446 0 0 0 0 0 0 0),(word 1922216327 0 0 0 0 0 0 0),(word 1283486059 0 0 0 0 0 0 0),(word 1748892463 0 0 0 0 0 0 0),(word 563064536 0 0 0 0 0 0 0),(word 1704917587 0 0 0 0 0 0 0),(word 1944865004 0 0 0 0 0 0 0),(word 1865734898 0 0 0 0 0 0 0),(word 1284398442 0 0 0 0 0 0 0),(word 169733586 0 0 0 0 0 0 0),(word 408817408 0 0 0 0 0 0 0),(word 1824955129 0 0 0 0 0 0 0),(word 1024079105 0 0 0 0 0 0 0),(word 1080661352 0 0 0 0 0 0 0),(word 1150349853 0 0 0 0 0 0 0),(word 2014567534 0 0 0 0 0 0 0),(word 2018929085 0 0 0 0 0 0 0),(word 200909051 1320764799 1082332203 438156014 0 0 0 0),(word 1436042106 1049639648 1458641489 1516813744 0 0 0 0),(word 1504912113 881536370 2055303202 797301946 0 0 0 0)]
theorem First11Word3 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨126201,by omega⟩ : Fin 262144) 3)) = First11Slot3 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First11Packed0 First11Packed1 First11Decode0 First11Decode1 3]
  funext l
  fin_cases l <;> rfl
#print axioms First11Decode0
#print axioms First11Decode1
#print axioms First11Word0
#print axioms First11Word1
#print axioms First11Word2
#print axioms First11Word3
end AspisRefine.PinnedArithmetic
