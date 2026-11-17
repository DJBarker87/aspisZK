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
def First04C1 : MixedLeafEncoding.C1 := ![(![1747161453,588849843,34793220,1808195495,518815311,652402268,1634332986,2091370167,756521391,1515884717,1942128800,1292821213,794195781,2110979486,330505515,66694232,1966314189,590256769,550155024,1894668920,1789875616,1527893675,734016069,577676095,252815776,1081801335],⟨⟨2043359104,1813931073⟩,⟨2019501407,362330109⟩⟩),(![135572358,933428794,1572523302,1567386384,113942827,892024865,1766392785,1289987855,1252775699,1494676753,866599989,451288633,1174995428,820233279,136869751,147754824,1860522248,1739108308,465943339,1310751810,1333148652,2140982732,1240239269,441436294,1361360177,1071864536],⟨⟨1904901346,45982724⟩,⟨393394356,276322086⟩⟩),(![1742529648,971773559,53304762,1643114735,2034039953,1894025331,658384409,1319616680,1226932374,1950000821,457206180,48516366,462456612,2145280021,1046775704,883335067,2082731229,16732769,2005402066,224432379,927913376,1454926274,760896419,810868852,1250529786,112594396],⟨⟨1164680221,2121871829⟩,⟨584440208,1861436567⟩⟩),(![885737397,1716676498,1153481814,402100091,1222887674,1766450543,800788684,55524961,323636476,2086347869,810563521,1415000444,880707213,101140237,151993893,552531401,1738220096,174682902,1038563845,1538081298,917362966,1542118207,46476393,58817272,1588011443,1108797346],⟨⟨1397473273,823530099⟩,⟨924328148,1784608657⟩⟩)]
def First04C2 : MixedLeafEncoding.C2 := ![![⟨⟨293134387,323692840⟩,⟨715978701,1507716841⟩⟩,⟨⟨1399490944,1792364153⟩,⟨530058607,863043463⟩⟩],![⟨⟨995433694,2014536191⟩,⟨708541578,2054068767⟩⟩,⟨⟨1074197527,302747736⟩,⟨1280316451,1761897778⟩⟩],![⟨⟨1178278744,1355967586⟩,⟨353536027,385060111⟩⟩,⟨⟨1925304946,464048165⟩,⟨574343157,1805267727⟩⟩],![⟨⟨773138958,1162378373⟩,⟨292429134,1394949302⟩⟩,⟨⟨1279725290,2081504145⟩,⟨252750276,1135796928⟩⟩]]
theorem First04EncodeSlot0 : MixedLeafEncoding.encodeC1Slot (First04C1 0) = octets [109,145,35,104,179,34,25,35,4,231,18,2,167,223,198,107,79,126,236,30,92,222,226,38,58,241,105,97,183,198,167,124,175,153,23,45,173,144,90,90,160,136,194,115,221,226,14,77,69,119,86,47,158,253,210,125,43,29,179,19,88,172,249,3,205,146,51,117,129,154,46,35,16,179,202,32,120,90,238,112,160,85,175,106,171,206,17,91,69,50,192,43,63,163,110,34,160,169,17,15,119,250,122,64,128,47,203,121,65,100,30,108,95,37,95,120,253,183,152,21] := by rfl
theorem First04EncodeSlot1 : MixedLeafEncoding.encodeC1Slot (First04C1 1) = octets [134,171,20,8,58,254,162,55,38,205,186,93,16,107,108,93,43,161,202,6,33,56,43,53,209,3,73,105,15,167,227,76,19,215,171,74,17,245,22,89,53,68,167,51,57,30,230,26,228,1,9,70,63,196,227,48,119,119,40,8,72,143,206,8,8,81,229,110,212,175,168,103,43,187,197,27,66,124,32,78,236,59,118,79,204,205,156,127,165,140,236,73,134,200,79,26,49,181,36,81,216,90,227,63,226,124,138,113,4,164,189,2,180,184,114,23,38,87,120,16] := by rfl
theorem First04EncodeSlot2 : MixedLeafEncoding.encodeC1Slot (First04C1 2) = octets [112,228,220,103,119,22,236,57,186,93,45,3,239,240,239,97,145,252,60,121,115,136,228,112,25,38,62,39,168,192,167,78,150,128,33,73,181,166,58,116,164,105,64,27,14,77,228,2,36,135,144,27,21,96,222,127,152,135,100,62,155,159,166,52,221,244,35,124,97,82,255,0,210,1,136,119,251,144,96,13,160,213,78,55,194,105,184,86,163,91,90,45,116,224,84,48,250,145,137,74,220,13,182,6,29,156,107,69,213,49,121,126,144,217,213,34,151,68,243,110] := by rfl
theorem First04EncodeSlot3 : MixedLeafEncoding.encodeC1Slot (First04C1 3) = octets [181,71,203,52,146,103,82,102,86,188,192,68,123,143,247,23,250,200,227,72,111,229,73,105,204,16,187,47,97,62,79,3,252,76,74,19,93,36,91,124,193,55,80,48,124,49,87,84,141,134,126,52,13,71,7,6,37,62,15,9,201,245,238,32,64,34,155,103,22,115,105,10,5,58,231,61,18,66,173,91,22,217,173,54,63,219,234,91,105,44,197,2,248,122,129,3,179,33,167,94,162,231,22,66,249,191,75,83,115,18,22,49,212,32,24,55,145,247,94,106] := by rfl
theorem First04Selected0 : selectedPosition pinnedQueries 0 208154 = some 4 := by rfl
theorem First04Packed0 : packed pinnedParsed pinnedQueries 0 208154 = some (slice proofBytes 13383 480) := by
  exact packed_first_selected _ _ 0 208154 4 (by omega) First04Selected0
theorem First04Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 13383 480) = some First04C1 := by
  rw [leaf0_4Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  change MixedLeafEncoding.encodeC1Slot (First04C1 0) ++ (MixedLeafEncoding.encodeC1Slot (First04C1 1) ++ (MixedLeafEncoding.encodeC1Slot (First04C1 2) ++ (MixedLeafEncoding.encodeC1Slot (First04C1 3) ++ []))) = _
  rw [First04EncodeSlot0,First04EncodeSlot1,First04EncodeSlot2,First04EncodeSlot3]
  apply eq_from_slices 8 64 _ _ (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega) (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega)
  intro k hk
  interval_cases k
  all_goals simp only [slice,List.drop_append,List.take_append,take_octets,drop_octets,nil_octets,octets_length,List.length_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.drop_nil,List.take_succ_cons,List.take_zero,List.take_nil,List.nil_append,List.append_nil,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul] <;> rfl
theorem First04Selected1 : selectedPosition pinnedQueries 1 208154 = some 4 := by rfl
theorem First04Packed1 : packed pinnedParsed pinnedQueries 1 208154 = some (slice proofBytes 13863 128) := by
  exact packed_first_selected _ _ 1 208154 4 (by omega) First04Selected1
theorem First04Decode1 : MixedLeafDecoder.decodeC2 (slice proofBytes 13863 128) = some First04C2 := by
  rw [leaf1_4Payload]
  apply (MixedLeafDecoder.decodeC2_eq_some_iff _ _).mpr
  rfl
def First04Slot0 : Fin 29 → WideExact := ![(word 1747161453 0 0 0 0 0 0 0),(word 588849843 0 0 0 0 0 0 0),(word 34793220 0 0 0 0 0 0 0),(word 1808195495 0 0 0 0 0 0 0),(word 518815311 0 0 0 0 0 0 0),(word 652402268 0 0 0 0 0 0 0),(word 1634332986 0 0 0 0 0 0 0),(word 2091370167 0 0 0 0 0 0 0),(word 756521391 0 0 0 0 0 0 0),(word 1515884717 0 0 0 0 0 0 0),(word 1942128800 0 0 0 0 0 0 0),(word 1292821213 0 0 0 0 0 0 0),(word 794195781 0 0 0 0 0 0 0),(word 2110979486 0 0 0 0 0 0 0),(word 330505515 0 0 0 0 0 0 0),(word 66694232 0 0 0 0 0 0 0),(word 1966314189 0 0 0 0 0 0 0),(word 590256769 0 0 0 0 0 0 0),(word 550155024 0 0 0 0 0 0 0),(word 1894668920 0 0 0 0 0 0 0),(word 1789875616 0 0 0 0 0 0 0),(word 1527893675 0 0 0 0 0 0 0),(word 734016069 0 0 0 0 0 0 0),(word 577676095 0 0 0 0 0 0 0),(word 252815776 0 0 0 0 0 0 0),(word 1081801335 0 0 0 0 0 0 0),(word 293134387 323692840 715978701 1507716841 0 0 0 0),(word 1399490944 1792364153 530058607 863043463 0 0 0 0),(word 2043359104 1813931073 2019501407 362330109 0 0 0 0)]
theorem First04Word0 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨208154,by omega⟩ : Fin 262144) 0)) = First04Slot0 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First04Packed0 First04Packed1 First04Decode0 First04Decode1 0]
  funext l
  fin_cases l <;> rfl
def First04Slot1 : Fin 29 → WideExact := ![(word 135572358 0 0 0 0 0 0 0),(word 933428794 0 0 0 0 0 0 0),(word 1572523302 0 0 0 0 0 0 0),(word 1567386384 0 0 0 0 0 0 0),(word 113942827 0 0 0 0 0 0 0),(word 892024865 0 0 0 0 0 0 0),(word 1766392785 0 0 0 0 0 0 0),(word 1289987855 0 0 0 0 0 0 0),(word 1252775699 0 0 0 0 0 0 0),(word 1494676753 0 0 0 0 0 0 0),(word 866599989 0 0 0 0 0 0 0),(word 451288633 0 0 0 0 0 0 0),(word 1174995428 0 0 0 0 0 0 0),(word 820233279 0 0 0 0 0 0 0),(word 136869751 0 0 0 0 0 0 0),(word 147754824 0 0 0 0 0 0 0),(word 1860522248 0 0 0 0 0 0 0),(word 1739108308 0 0 0 0 0 0 0),(word 465943339 0 0 0 0 0 0 0),(word 1310751810 0 0 0 0 0 0 0),(word 1333148652 0 0 0 0 0 0 0),(word 2140982732 0 0 0 0 0 0 0),(word 1240239269 0 0 0 0 0 0 0),(word 441436294 0 0 0 0 0 0 0),(word 1361360177 0 0 0 0 0 0 0),(word 1071864536 0 0 0 0 0 0 0),(word 995433694 2014536191 708541578 2054068767 0 0 0 0),(word 1074197527 302747736 1280316451 1761897778 0 0 0 0),(word 1904901346 45982724 393394356 276322086 0 0 0 0)]
theorem First04Word1 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨208154,by omega⟩ : Fin 262144) 1)) = First04Slot1 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First04Packed0 First04Packed1 First04Decode0 First04Decode1 1]
  funext l
  fin_cases l <;> rfl
def First04Slot2 : Fin 29 → WideExact := ![(word 1742529648 0 0 0 0 0 0 0),(word 971773559 0 0 0 0 0 0 0),(word 53304762 0 0 0 0 0 0 0),(word 1643114735 0 0 0 0 0 0 0),(word 2034039953 0 0 0 0 0 0 0),(word 1894025331 0 0 0 0 0 0 0),(word 658384409 0 0 0 0 0 0 0),(word 1319616680 0 0 0 0 0 0 0),(word 1226932374 0 0 0 0 0 0 0),(word 1950000821 0 0 0 0 0 0 0),(word 457206180 0 0 0 0 0 0 0),(word 48516366 0 0 0 0 0 0 0),(word 462456612 0 0 0 0 0 0 0),(word 2145280021 0 0 0 0 0 0 0),(word 1046775704 0 0 0 0 0 0 0),(word 883335067 0 0 0 0 0 0 0),(word 2082731229 0 0 0 0 0 0 0),(word 16732769 0 0 0 0 0 0 0),(word 2005402066 0 0 0 0 0 0 0),(word 224432379 0 0 0 0 0 0 0),(word 927913376 0 0 0 0 0 0 0),(word 1454926274 0 0 0 0 0 0 0),(word 760896419 0 0 0 0 0 0 0),(word 810868852 0 0 0 0 0 0 0),(word 1250529786 0 0 0 0 0 0 0),(word 112594396 0 0 0 0 0 0 0),(word 1178278744 1355967586 353536027 385060111 0 0 0 0),(word 1925304946 464048165 574343157 1805267727 0 0 0 0),(word 1164680221 2121871829 584440208 1861436567 0 0 0 0)]
theorem First04Word2 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨208154,by omega⟩ : Fin 262144) 2)) = First04Slot2 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First04Packed0 First04Packed1 First04Decode0 First04Decode1 2]
  funext l
  fin_cases l <;> rfl
def First04Slot3 : Fin 29 → WideExact := ![(word 885737397 0 0 0 0 0 0 0),(word 1716676498 0 0 0 0 0 0 0),(word 1153481814 0 0 0 0 0 0 0),(word 402100091 0 0 0 0 0 0 0),(word 1222887674 0 0 0 0 0 0 0),(word 1766450543 0 0 0 0 0 0 0),(word 800788684 0 0 0 0 0 0 0),(word 55524961 0 0 0 0 0 0 0),(word 323636476 0 0 0 0 0 0 0),(word 2086347869 0 0 0 0 0 0 0),(word 810563521 0 0 0 0 0 0 0),(word 1415000444 0 0 0 0 0 0 0),(word 880707213 0 0 0 0 0 0 0),(word 101140237 0 0 0 0 0 0 0),(word 151993893 0 0 0 0 0 0 0),(word 552531401 0 0 0 0 0 0 0),(word 1738220096 0 0 0 0 0 0 0),(word 174682902 0 0 0 0 0 0 0),(word 1038563845 0 0 0 0 0 0 0),(word 1538081298 0 0 0 0 0 0 0),(word 917362966 0 0 0 0 0 0 0),(word 1542118207 0 0 0 0 0 0 0),(word 46476393 0 0 0 0 0 0 0),(word 58817272 0 0 0 0 0 0 0),(word 1588011443 0 0 0 0 0 0 0),(word 1108797346 0 0 0 0 0 0 0),(word 773138958 1162378373 292429134 1394949302 0 0 0 0),(word 1279725290 2081504145 252750276 1135796928 0 0 0 0),(word 1397473273 823530099 924328148 1784608657 0 0 0 0)]
theorem First04Word3 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨208154,by omega⟩ : Fin 262144) 3)) = First04Slot3 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First04Packed0 First04Packed1 First04Decode0 First04Decode1 3]
  funext l
  fin_cases l <;> rfl
#print axioms First04Decode0
#print axioms First04Decode1
#print axioms First04Word0
#print axioms First04Word1
#print axioms First04Word2
#print axioms First04Word3
end AspisRefine.PinnedArithmetic
