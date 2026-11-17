import AspisPinnedTree0LeafGroup00
import AspisPinnedTree1LeafGroup00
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
def First10C1 : MixedLeafEncoding.C1 := ![(![1831227153,1951622945,54466046,1889451102,155835843,1814291695,64584726,830007931,1971135626,1124735015,432613668,908276276,1356583889,1520702360,1989744962,386450211,38690028,1935322921,4101151,1930950919,657527352,1512527107,1181523163,1544957901,1871430449,1375123240],⟨⟨1840328812,861842088⟩,⟨1641431403,1718220181⟩⟩),(![620049820,1909643819,398659573,819923917,706400316,2118091543,1486239607,1179561430,297653823,403046313,117890824,9637197,522714660,1307177689,24582311,1662741391,1646729747,1025966353,1352135603,1047934335,548375560,1668936619,189120345,1800407492,1596151457,896944535],⟨⟨276015046,1438503971⟩,⟨189821015,497840011⟩⟩),(![1313584019,1362591586,1620625228,1993907286,1608152433,713433581,1555186295,1030125,1478311474,1175839095,977536424,2092082407,705479849,1758604915,1809473274,1419849410,2092119141,1813211449,192887474,1205695459,1231996670,1219755612,481793867,1894774347,396806107,1739747023],⟨⟨1562404657,108337782⟩,⟨302479939,659914551⟩⟩),(![110250917,1443443981,1458091381,1755392830,1864438978,1280104918,967771522,1104075311,384105779,152093719,513482592,1575795822,2132183634,1447450749,485355333,1128399723,318407085,109286690,50714784,1271948297,268611475,747012535,683191679,2095330510,1351535876,1914315167],⟨⟨285196313,465443023⟩,⟨53574334,1144357293⟩⟩)]
def First10C2 : MixedLeafEncoding.C2 := ![![⟨⟨1202084952,1969926380⟩,⟨569164840,557882691⟩⟩,⟨⟨305216091,2123866996⟩,⟨45105193,94653378⟩⟩],![⟨⟨911654610,1206566582⟩,⟨620099061,1859804154⟩⟩,⟨⟨393688820,445721177⟩,⟨1612215419,922411512⟩⟩],![⟨⟨1859407999,1101766037⟩,⟨585567929,857937158⟩⟩,⟨⟨1039660346,334320917⟩,⟨1910686159,2105622838⟩⟩],![⟨⟨2052811767,997060896⟩,⟨295915448,722437407⟩⟩,⟨⟨519271888,1508770890⟩,⟨1924734966,1481795814⟩⟩]]
theorem First10EncodeSlot0 : MixedLeafEncoding.encodeC1Slot (First10C1 0) = octets [17,79,38,109,33,103,83,116,254,21,63,3,94,188,158,112,195,221,73,9,239,228,35,108,22,124,217,3,123,234,120,49,138,36,125,117,39,24,10,67,36,41,201,25,52,50,35,54,209,211,219,80,152,19,164,90,66,25,153,118,35,195,8,23,236,92,78,2,41,175,90,115,31,148,62,0,7,249,23,115,56,18,49,39,3,85,39,90,219,156,108,70,205,47,22,92,49,195,139,111,40,183,246,81,108,48,177,109,168,170,94,51,107,65,214,97,149,245,105,102] := by rfl
theorem First10EncodeSlot1 : MixedLeafEncoding.encodeC1Slot (First10C1 1) = octets [156,53,245,36,43,218,210,113,245,15,195,23,205,11,223,48,60,208,26,42,23,131,63,126,119,55,150,88,214,173,78,70,63,214,189,17,169,255,5,24,8,223,6,7,77,13,147,0,36,254,39,31,217,242,233,77,167,24,119,1,143,107,27,99,19,26,39,98,17,1,39,61,179,243,151,80,127,53,118,62,8,140,175,32,171,243,121,99,89,191,69,11,196,9,80,107,161,86,35,95,151,73,118,53,198,167,115,16,35,212,189,85,87,112,80,11,139,111,172,29] := by rfl
theorem First10EncodeSlot2 : MixedLeafEncoding.encodeC1Slot (First10C1 2) = octets [147,179,75,78,98,127,55,81,76,199,152,96,86,156,216,118,113,117,218,95,237,33,134,42,119,66,178,92,237,183,15,0,50,62,29,88,119,225,21,70,168,5,68,58,231,164,178,124,169,196,12,42,115,46,210,104,250,94,218,107,194,46,161,84,101,52,179,124,57,105,19,108,178,58,127,11,227,115,221,71,254,198,110,73,92,254,179,72,75,151,183,28,75,246,239,112,219,199,166,23,207,110,178,103,49,103,32,93,118,26,117,6,67,122,7,18,55,127,85,39] := by rfl
theorem First10EncodeSlot3 : MixedLeafEncoding.encodeC1Slot (First10C1 3) = octets [165,75,146,6,13,53,9,86,117,181,232,86,62,43,161,104,194,20,33,111,214,217,76,76,130,5,175,57,47,218,206,65,51,253,228,22,23,196,16,9,96,31,155,30,110,188,236,93,82,138,22,127,125,88,70,86,69,239,237,28,107,3,66,67,173,129,250,18,34,149,131,6,160,216,5,3,9,100,208,75,147,175,2,16,183,129,134,44,127,173,184,40,206,52,228,124,4,205,142,80,159,33,26,114,25,192,255,16,207,24,190,27,190,122,49,3,173,129,53,68] := by rfl
theorem First10Selected0 : selectedPosition pinnedQueries 0 3649 = some 10 := by rfl
theorem First10Packed0 : packed pinnedParsed pinnedQueries 0 3649 = some (slice proofBytes 18375 480) := by
  exact packed_first_selected _ _ 0 3649 10 (by omega) First10Selected0
theorem First10Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 18375 480) = some First10C1 := by
  rw [leaf0_10Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  change MixedLeafEncoding.encodeC1Slot (First10C1 0) ++ (MixedLeafEncoding.encodeC1Slot (First10C1 1) ++ (MixedLeafEncoding.encodeC1Slot (First10C1 2) ++ (MixedLeafEncoding.encodeC1Slot (First10C1 3) ++ []))) = _
  rw [First10EncodeSlot0,First10EncodeSlot1,First10EncodeSlot2,First10EncodeSlot3]
  apply eq_from_slices 8 64 _ _ (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega) (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega)
  intro k hk
  interval_cases k
  all_goals simp only [slice,List.drop_append,List.take_append,take_octets,drop_octets,nil_octets,octets_length,List.length_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.drop_nil,List.take_succ_cons,List.take_zero,List.take_nil,List.nil_append,List.append_nil,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul] <;> rfl
theorem First10Selected1 : selectedPosition pinnedQueries 1 3649 = some 10 := by rfl
theorem First10Packed1 : packed pinnedParsed pinnedQueries 1 3649 = some (slice proofBytes 18855 128) := by
  exact packed_first_selected _ _ 1 3649 10 (by omega) First10Selected1
theorem First10Decode1 : MixedLeafDecoder.decodeC2 (slice proofBytes 18855 128) = some First10C2 := by
  rw [leaf1_10Payload]
  apply (MixedLeafDecoder.decodeC2_eq_some_iff _ _).mpr
  rfl
def First10Slot0 : Fin 29 → WideExact := ![(word 1831227153 0 0 0 0 0 0 0),(word 1951622945 0 0 0 0 0 0 0),(word 54466046 0 0 0 0 0 0 0),(word 1889451102 0 0 0 0 0 0 0),(word 155835843 0 0 0 0 0 0 0),(word 1814291695 0 0 0 0 0 0 0),(word 64584726 0 0 0 0 0 0 0),(word 830007931 0 0 0 0 0 0 0),(word 1971135626 0 0 0 0 0 0 0),(word 1124735015 0 0 0 0 0 0 0),(word 432613668 0 0 0 0 0 0 0),(word 908276276 0 0 0 0 0 0 0),(word 1356583889 0 0 0 0 0 0 0),(word 1520702360 0 0 0 0 0 0 0),(word 1989744962 0 0 0 0 0 0 0),(word 386450211 0 0 0 0 0 0 0),(word 38690028 0 0 0 0 0 0 0),(word 1935322921 0 0 0 0 0 0 0),(word 4101151 0 0 0 0 0 0 0),(word 1930950919 0 0 0 0 0 0 0),(word 657527352 0 0 0 0 0 0 0),(word 1512527107 0 0 0 0 0 0 0),(word 1181523163 0 0 0 0 0 0 0),(word 1544957901 0 0 0 0 0 0 0),(word 1871430449 0 0 0 0 0 0 0),(word 1375123240 0 0 0 0 0 0 0),(word 1202084952 1969926380 569164840 557882691 0 0 0 0),(word 305216091 2123866996 45105193 94653378 0 0 0 0),(word 1840328812 861842088 1641431403 1718220181 0 0 0 0)]
theorem First10Word0 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨3649,by omega⟩ : Fin 262144) 0)) = First10Slot0 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First10Packed0 First10Packed1 First10Decode0 First10Decode1 0]
  funext l
  fin_cases l <;> rfl
def First10Slot1 : Fin 29 → WideExact := ![(word 620049820 0 0 0 0 0 0 0),(word 1909643819 0 0 0 0 0 0 0),(word 398659573 0 0 0 0 0 0 0),(word 819923917 0 0 0 0 0 0 0),(word 706400316 0 0 0 0 0 0 0),(word 2118091543 0 0 0 0 0 0 0),(word 1486239607 0 0 0 0 0 0 0),(word 1179561430 0 0 0 0 0 0 0),(word 297653823 0 0 0 0 0 0 0),(word 403046313 0 0 0 0 0 0 0),(word 117890824 0 0 0 0 0 0 0),(word 9637197 0 0 0 0 0 0 0),(word 522714660 0 0 0 0 0 0 0),(word 1307177689 0 0 0 0 0 0 0),(word 24582311 0 0 0 0 0 0 0),(word 1662741391 0 0 0 0 0 0 0),(word 1646729747 0 0 0 0 0 0 0),(word 1025966353 0 0 0 0 0 0 0),(word 1352135603 0 0 0 0 0 0 0),(word 1047934335 0 0 0 0 0 0 0),(word 548375560 0 0 0 0 0 0 0),(word 1668936619 0 0 0 0 0 0 0),(word 189120345 0 0 0 0 0 0 0),(word 1800407492 0 0 0 0 0 0 0),(word 1596151457 0 0 0 0 0 0 0),(word 896944535 0 0 0 0 0 0 0),(word 911654610 1206566582 620099061 1859804154 0 0 0 0),(word 393688820 445721177 1612215419 922411512 0 0 0 0),(word 276015046 1438503971 189821015 497840011 0 0 0 0)]
theorem First10Word1 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨3649,by omega⟩ : Fin 262144) 1)) = First10Slot1 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First10Packed0 First10Packed1 First10Decode0 First10Decode1 1]
  funext l
  fin_cases l <;> rfl
def First10Slot2 : Fin 29 → WideExact := ![(word 1313584019 0 0 0 0 0 0 0),(word 1362591586 0 0 0 0 0 0 0),(word 1620625228 0 0 0 0 0 0 0),(word 1993907286 0 0 0 0 0 0 0),(word 1608152433 0 0 0 0 0 0 0),(word 713433581 0 0 0 0 0 0 0),(word 1555186295 0 0 0 0 0 0 0),(word 1030125 0 0 0 0 0 0 0),(word 1478311474 0 0 0 0 0 0 0),(word 1175839095 0 0 0 0 0 0 0),(word 977536424 0 0 0 0 0 0 0),(word 2092082407 0 0 0 0 0 0 0),(word 705479849 0 0 0 0 0 0 0),(word 1758604915 0 0 0 0 0 0 0),(word 1809473274 0 0 0 0 0 0 0),(word 1419849410 0 0 0 0 0 0 0),(word 2092119141 0 0 0 0 0 0 0),(word 1813211449 0 0 0 0 0 0 0),(word 192887474 0 0 0 0 0 0 0),(word 1205695459 0 0 0 0 0 0 0),(word 1231996670 0 0 0 0 0 0 0),(word 1219755612 0 0 0 0 0 0 0),(word 481793867 0 0 0 0 0 0 0),(word 1894774347 0 0 0 0 0 0 0),(word 396806107 0 0 0 0 0 0 0),(word 1739747023 0 0 0 0 0 0 0),(word 1859407999 1101766037 585567929 857937158 0 0 0 0),(word 1039660346 334320917 1910686159 2105622838 0 0 0 0),(word 1562404657 108337782 302479939 659914551 0 0 0 0)]
theorem First10Word2 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨3649,by omega⟩ : Fin 262144) 2)) = First10Slot2 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First10Packed0 First10Packed1 First10Decode0 First10Decode1 2]
  funext l
  fin_cases l <;> rfl
def First10Slot3 : Fin 29 → WideExact := ![(word 110250917 0 0 0 0 0 0 0),(word 1443443981 0 0 0 0 0 0 0),(word 1458091381 0 0 0 0 0 0 0),(word 1755392830 0 0 0 0 0 0 0),(word 1864438978 0 0 0 0 0 0 0),(word 1280104918 0 0 0 0 0 0 0),(word 967771522 0 0 0 0 0 0 0),(word 1104075311 0 0 0 0 0 0 0),(word 384105779 0 0 0 0 0 0 0),(word 152093719 0 0 0 0 0 0 0),(word 513482592 0 0 0 0 0 0 0),(word 1575795822 0 0 0 0 0 0 0),(word 2132183634 0 0 0 0 0 0 0),(word 1447450749 0 0 0 0 0 0 0),(word 485355333 0 0 0 0 0 0 0),(word 1128399723 0 0 0 0 0 0 0),(word 318407085 0 0 0 0 0 0 0),(word 109286690 0 0 0 0 0 0 0),(word 50714784 0 0 0 0 0 0 0),(word 1271948297 0 0 0 0 0 0 0),(word 268611475 0 0 0 0 0 0 0),(word 747012535 0 0 0 0 0 0 0),(word 683191679 0 0 0 0 0 0 0),(word 2095330510 0 0 0 0 0 0 0),(word 1351535876 0 0 0 0 0 0 0),(word 1914315167 0 0 0 0 0 0 0),(word 2052811767 997060896 295915448 722437407 0 0 0 0),(word 519271888 1508770890 1924734966 1481795814 0 0 0 0),(word 285196313 465443023 53574334 1144357293 0 0 0 0)]
theorem First10Word3 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨3649,by omega⟩ : Fin 262144) 3)) = First10Slot3 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First10Packed0 First10Packed1 First10Decode0 First10Decode1 3]
  funext l
  fin_cases l <;> rfl
#print axioms First10Decode0
#print axioms First10Decode1
#print axioms First10Word0
#print axioms First10Word1
#print axioms First10Word2
#print axioms First10Word3
end AspisRefine.PinnedArithmetic
