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
theorem First11Selected0 : selectedPosition pinnedQueries 0 126201 = some 11 := by rfl
theorem First11Packed0 : packed pinnedParsed pinnedQueries 0 126201 = some (slice proofBytes 19207 480) := by
  exact packed_first_selected _ _ 0 126201 11 (by omega) First11Selected0
theorem First11Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 19207 480) = some First11C1 := by
  rw [leaf0_11Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  rfl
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
