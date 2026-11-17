import AspisPinnedTree0LeafGroup03
import AspisPinnedTree1LeafGroup03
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
def First06C1 : MixedLeafEncoding.C1 := ![(![1690425114,282013087,1454892163,1909638544,1412124745,1564399371,2060912882,84558139,461088031,2025578318,534876177,2120681201,28788884,1330960133,1283344919,1256739843,1430608744,196570222,612498432,1442578011,26802298,1716960273,729514705,1653094023,1213773082,2140427237],⟨⟨276066092,463799986⟩,⟨1273885595,1069291301⟩⟩),(![673806352,948273933,1783037129,1508193421,299055347,1984543205,1844022734,2079981957,2057403693,1715622463,1221002383,1235211450,1255326606,1075181556,1547692560,18622866,2046787351,1485302326,1760040689,1426267488,453987246,326909168,1255593683,25145271,510618182,1835771751],⟨⟨239528923,2027559923⟩,⟨200181794,356803571⟩⟩),(![1525095911,1244525096,1051046463,1977881264,2044906536,1473507621,949599329,2075683816,1872973501,1119794229,1403893473,1145142386,629560428,1151269383,464405267,352384471,140339990,617844194,816649860,1439027477,700535541,260537976,762900116,2129897722,615790418,497679290],⟨⟨398998710,387277005⟩,⟨1791103089,1411607353⟩⟩),(![1082537594,729120529,860074606,941230283,767899371,1437401096,1657569411,1940135028,1620905389,1548819859,631189841,1772912881,419177404,592903509,1935025884,1909381850,1507211762,209374642,2119019832,1520892985,1676957678,520042732,828612031,2147413781,525877881,1368234179],⟨⟨6486385,852091410⟩,⟨1672208841,1126595713⟩⟩)]
def First06C2 : MixedLeafEncoding.C2 := ![![⟨⟨1424880966,380802174⟩,⟨1316807441,209011315⟩⟩,⟨⟨2067866848,851539959⟩,⟨1809327409,1535367355⟩⟩],![⟨⟨108774779,1965366767⟩,⟨457295082,1227742854⟩⟩,⟨⟨1055980119,1880830128⟩,⟨124847968,1413317110⟩⟩],![⟨⟨249794280,796374542⟩,⟨1290820251,832074749⟩⟩,⟨⟨1606926843,1657025782⟩,⟨2112900239,1556604818⟩⟩],![⟨⟨1432831947,970633057⟩,⟨670654912,883385373⟩⟩,⟨⟨1464153472,383626146⟩,⟨2130021383,82582235⟩⟩]]
theorem First06EncodeSlot0 : MixedLeafEncoding.encodeC1Slot (First06C1 0) = octets [26,215,193,100,159,45,207,16,131,228,183,86,144,197,210,113,73,80,43,84,11,215,62,93,242,8,215,122,59,65,10,5,31,165,123,27,78,223,187,120,17,144,225,31,241,6,103,126,148,72,183,1,5,215,84,79,23,74,126,76,3,84,232,74,104,91,69,85,110,108,183,11,0,252,129,36,91,254,251,85,122,248,152,1,17,188,86,102,209,130,123,43,135,54,136,98,26,181,88,72,229,83,148,127,44,111,116,16,178,6,165,27,155,243,237,75,37,23,188,63] := by rfl
theorem First06EncodeSlot1 : MixedLeafEncoding.encodeC1Slot (First06C1 1) = octets [16,120,41,40,13,131,133,56,201,252,70,106,141,52,229,89,243,56,211,17,229,185,73,118,206,141,233,109,133,1,250,123,45,125,161,122,63,82,66,102,143,4,199,72,186,212,159,73,142,195,210,74,244,247,21,64,16,234,63,92,146,41,28,1,23,127,255,121,54,234,135,88,241,22,232,104,96,29,3,85,174,75,15,27,240,60,124,19,211,214,214,74,183,175,127,1,70,106,111,30,103,167,107,109,219,235,70,14,243,27,218,120,34,136,238,11,243,99,68,21] := by rfl
theorem First06EncodeSlot2 : MixedLeafEncoding.encodeC1Slot (First06C1 2) = octets [231,29,231,90,40,242,45,74,63,178,165,62,176,18,228,117,40,204,226,121,37,241,211,87,97,188,153,56,232,107,184,123,189,78,163,111,53,180,190,66,225,182,173,83,114,124,65,68,108,84,134,37,7,250,158,68,19,67,174,27,215,245,0,21,22,107,93,8,226,141,211,36,132,22,173,48,21,209,197,85,245,82,193,41,120,126,135,15,148,238,120,45,250,168,243,126,82,55,180,36,186,251,169,29,182,60,200,23,205,96,21,23,113,16,194,106,57,107,35,84] := by rfl
theorem First06EncodeSlot3 : MixedLeafEncoding.encodeC1Slot (First06C1 3) = octets [122,54,134,64,17,127,117,43,110,178,67,51,203,8,26,56,235,54,197,45,8,0,173,85,131,128,204,98,116,28,164,115,173,13,157,96,147,29,81,92,81,49,159,37,241,128,172,105,188,35,252,24,85,253,86,35,220,38,86,115,218,218,206,113,242,57,214,89,178,205,122,12,56,173,77,126,57,252,166,90,238,87,244,99,236,56,255,30,191,157,99,49,21,239,254,127,121,66,88,31,195,152,141,81,113,249,98,0,18,226,201,50,201,225,171,99,129,124,38,67] := by rfl
theorem First06Selected0 : selectedPosition pinnedQueries 0 190760 = some 6 := by rfl
theorem First06Packed0 : packed pinnedParsed pinnedQueries 0 190760 = some (slice proofBytes 15047 480) := by
  exact packed_first_selected _ _ 0 190760 6 (by omega) First06Selected0
theorem First06Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 15047 480) = some First06C1 := by
  rw [leaf0_6Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  change MixedLeafEncoding.encodeC1Slot (First06C1 0) ++ (MixedLeafEncoding.encodeC1Slot (First06C1 1) ++ (MixedLeafEncoding.encodeC1Slot (First06C1 2) ++ (MixedLeafEncoding.encodeC1Slot (First06C1 3) ++ []))) = _
  rw [First06EncodeSlot0,First06EncodeSlot1,First06EncodeSlot2,First06EncodeSlot3]
  apply eq_from_slices 8 64 _ _ (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega) (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega)
  intro k hk
  interval_cases k
  all_goals simp only [slice,List.drop_append,List.take_append,take_octets,drop_octets,nil_octets,octets_length,List.length_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.drop_nil,List.take_succ_cons,List.take_zero,List.take_nil,List.nil_append,List.append_nil,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul] <;> rfl
theorem First06Selected1 : selectedPosition pinnedQueries 1 190760 = some 6 := by rfl
theorem First06Packed1 : packed pinnedParsed pinnedQueries 1 190760 = some (slice proofBytes 15527 128) := by
  exact packed_first_selected _ _ 1 190760 6 (by omega) First06Selected1
theorem First06Decode1 : MixedLeafDecoder.decodeC2 (slice proofBytes 15527 128) = some First06C2 := by
  rw [leaf1_6Payload]
  apply (MixedLeafDecoder.decodeC2_eq_some_iff _ _).mpr
  rfl
def First06Slot0 : Fin 29 → WideExact := ![(word 1690425114 0 0 0 0 0 0 0),(word 282013087 0 0 0 0 0 0 0),(word 1454892163 0 0 0 0 0 0 0),(word 1909638544 0 0 0 0 0 0 0),(word 1412124745 0 0 0 0 0 0 0),(word 1564399371 0 0 0 0 0 0 0),(word 2060912882 0 0 0 0 0 0 0),(word 84558139 0 0 0 0 0 0 0),(word 461088031 0 0 0 0 0 0 0),(word 2025578318 0 0 0 0 0 0 0),(word 534876177 0 0 0 0 0 0 0),(word 2120681201 0 0 0 0 0 0 0),(word 28788884 0 0 0 0 0 0 0),(word 1330960133 0 0 0 0 0 0 0),(word 1283344919 0 0 0 0 0 0 0),(word 1256739843 0 0 0 0 0 0 0),(word 1430608744 0 0 0 0 0 0 0),(word 196570222 0 0 0 0 0 0 0),(word 612498432 0 0 0 0 0 0 0),(word 1442578011 0 0 0 0 0 0 0),(word 26802298 0 0 0 0 0 0 0),(word 1716960273 0 0 0 0 0 0 0),(word 729514705 0 0 0 0 0 0 0),(word 1653094023 0 0 0 0 0 0 0),(word 1213773082 0 0 0 0 0 0 0),(word 2140427237 0 0 0 0 0 0 0),(word 1424880966 380802174 1316807441 209011315 0 0 0 0),(word 2067866848 851539959 1809327409 1535367355 0 0 0 0),(word 276066092 463799986 1273885595 1069291301 0 0 0 0)]
theorem First06Word0 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨190760,by omega⟩ : Fin 262144) 0)) = First06Slot0 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First06Packed0 First06Packed1 First06Decode0 First06Decode1 0]
  funext l
  fin_cases l <;> rfl
def First06Slot1 : Fin 29 → WideExact := ![(word 673806352 0 0 0 0 0 0 0),(word 948273933 0 0 0 0 0 0 0),(word 1783037129 0 0 0 0 0 0 0),(word 1508193421 0 0 0 0 0 0 0),(word 299055347 0 0 0 0 0 0 0),(word 1984543205 0 0 0 0 0 0 0),(word 1844022734 0 0 0 0 0 0 0),(word 2079981957 0 0 0 0 0 0 0),(word 2057403693 0 0 0 0 0 0 0),(word 1715622463 0 0 0 0 0 0 0),(word 1221002383 0 0 0 0 0 0 0),(word 1235211450 0 0 0 0 0 0 0),(word 1255326606 0 0 0 0 0 0 0),(word 1075181556 0 0 0 0 0 0 0),(word 1547692560 0 0 0 0 0 0 0),(word 18622866 0 0 0 0 0 0 0),(word 2046787351 0 0 0 0 0 0 0),(word 1485302326 0 0 0 0 0 0 0),(word 1760040689 0 0 0 0 0 0 0),(word 1426267488 0 0 0 0 0 0 0),(word 453987246 0 0 0 0 0 0 0),(word 326909168 0 0 0 0 0 0 0),(word 1255593683 0 0 0 0 0 0 0),(word 25145271 0 0 0 0 0 0 0),(word 510618182 0 0 0 0 0 0 0),(word 1835771751 0 0 0 0 0 0 0),(word 108774779 1965366767 457295082 1227742854 0 0 0 0),(word 1055980119 1880830128 124847968 1413317110 0 0 0 0),(word 239528923 2027559923 200181794 356803571 0 0 0 0)]
theorem First06Word1 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨190760,by omega⟩ : Fin 262144) 1)) = First06Slot1 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First06Packed0 First06Packed1 First06Decode0 First06Decode1 1]
  funext l
  fin_cases l <;> rfl
def First06Slot2 : Fin 29 → WideExact := ![(word 1525095911 0 0 0 0 0 0 0),(word 1244525096 0 0 0 0 0 0 0),(word 1051046463 0 0 0 0 0 0 0),(word 1977881264 0 0 0 0 0 0 0),(word 2044906536 0 0 0 0 0 0 0),(word 1473507621 0 0 0 0 0 0 0),(word 949599329 0 0 0 0 0 0 0),(word 2075683816 0 0 0 0 0 0 0),(word 1872973501 0 0 0 0 0 0 0),(word 1119794229 0 0 0 0 0 0 0),(word 1403893473 0 0 0 0 0 0 0),(word 1145142386 0 0 0 0 0 0 0),(word 629560428 0 0 0 0 0 0 0),(word 1151269383 0 0 0 0 0 0 0),(word 464405267 0 0 0 0 0 0 0),(word 352384471 0 0 0 0 0 0 0),(word 140339990 0 0 0 0 0 0 0),(word 617844194 0 0 0 0 0 0 0),(word 816649860 0 0 0 0 0 0 0),(word 1439027477 0 0 0 0 0 0 0),(word 700535541 0 0 0 0 0 0 0),(word 260537976 0 0 0 0 0 0 0),(word 762900116 0 0 0 0 0 0 0),(word 2129897722 0 0 0 0 0 0 0),(word 615790418 0 0 0 0 0 0 0),(word 497679290 0 0 0 0 0 0 0),(word 249794280 796374542 1290820251 832074749 0 0 0 0),(word 1606926843 1657025782 2112900239 1556604818 0 0 0 0),(word 398998710 387277005 1791103089 1411607353 0 0 0 0)]
theorem First06Word2 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨190760,by omega⟩ : Fin 262144) 2)) = First06Slot2 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First06Packed0 First06Packed1 First06Decode0 First06Decode1 2]
  funext l
  fin_cases l <;> rfl
def First06Slot3 : Fin 29 → WideExact := ![(word 1082537594 0 0 0 0 0 0 0),(word 729120529 0 0 0 0 0 0 0),(word 860074606 0 0 0 0 0 0 0),(word 941230283 0 0 0 0 0 0 0),(word 767899371 0 0 0 0 0 0 0),(word 1437401096 0 0 0 0 0 0 0),(word 1657569411 0 0 0 0 0 0 0),(word 1940135028 0 0 0 0 0 0 0),(word 1620905389 0 0 0 0 0 0 0),(word 1548819859 0 0 0 0 0 0 0),(word 631189841 0 0 0 0 0 0 0),(word 1772912881 0 0 0 0 0 0 0),(word 419177404 0 0 0 0 0 0 0),(word 592903509 0 0 0 0 0 0 0),(word 1935025884 0 0 0 0 0 0 0),(word 1909381850 0 0 0 0 0 0 0),(word 1507211762 0 0 0 0 0 0 0),(word 209374642 0 0 0 0 0 0 0),(word 2119019832 0 0 0 0 0 0 0),(word 1520892985 0 0 0 0 0 0 0),(word 1676957678 0 0 0 0 0 0 0),(word 520042732 0 0 0 0 0 0 0),(word 828612031 0 0 0 0 0 0 0),(word 2147413781 0 0 0 0 0 0 0),(word 525877881 0 0 0 0 0 0 0),(word 1368234179 0 0 0 0 0 0 0),(word 1432831947 970633057 670654912 883385373 0 0 0 0),(word 1464153472 383626146 2130021383 82582235 0 0 0 0),(word 6486385 852091410 1672208841 1126595713 0 0 0 0)]
theorem First06Word3 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨190760,by omega⟩ : Fin 262144) 3)) = First06Slot3 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First06Packed0 First06Packed1 First06Decode0 First06Decode1 3]
  funext l
  fin_cases l <;> rfl
#print axioms First06Decode0
#print axioms First06Decode1
#print axioms First06Word0
#print axioms First06Word1
#print axioms First06Word2
#print axioms First06Word3
end AspisRefine.PinnedArithmetic
