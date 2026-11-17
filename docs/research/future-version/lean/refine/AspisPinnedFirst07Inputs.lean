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
def First07C1 : MixedLeafEncoding.C1 := ![(![828838418,1469206739,1472993639,394586548,1078117572,1009632312,1540589070,1678277457,1046769610,1671987087,738887075,1665926145,1232266141,1007388951,1837459806,902868150,2115266004,1368180760,1094278875,856003992,1413058956,560531515,31006883,1565957295,1323105033,956549486],⟨⟨1223054067,643060026⟩,⟨800300810,608800777⟩⟩),(![1390674549,812838778,661459082,1593374012,1242654004,1057956610,1094062268,302676143,1825886441,1687826713,1223206883,2064201175,1515648398,1784109150,133433617,202984801,391562152,1536173310,1381729662,2003607651,2101709402,1796405441,1670196266,1789599530,1478928886,694029352],⟨⟨1733085906,1302329632⟩,⟨2047323268,680812236⟩⟩),(![549511806,1462730708,1529263832,1284886348,1699963546,1572059746,147422824,1582721178,1216040505,1217122210,275406382,1594366995,539421495,1174753529,1877050735,1048483554,1386540266,711382975,2055696768,1429650210,1481721343,567738346,908617965,260182856,1537678930,14503688],⟨⟨1892089872,397226743⟩,⟨1972519222,769009899⟩⟩),(![2113954916,1860031569,1418797189,1671948840,2050339711,1349000394,2001182100,506863115,1747836013,1230153533,475233043,1500593224,731882537,1152938543,1171709530,1724833867,532547515,1815698699,387496641,2076686310,1344025244,635573451,2010369834,259857382,528840709,1103767941],⟨⟨1876584834,2055993379⟩,⟨1940528235,235043226⟩⟩)]
def First07C2 : MixedLeafEncoding.C2 := ![![⟨⟨1103260462,1667007208⟩,⟨104314118,1462680127⟩⟩,⟨⟨972461124,1476501911⟩,⟨1641389186,653958404⟩⟩],![⟨⟨2012008267,1163804085⟩,⟨1835487455,1433745306⟩⟩,⟨⟨1331148002,1021013457⟩,⟨766546632,1682930582⟩⟩],![⟨⟨392013790,305962221⟩,⟨750893099,652882107⟩⟩,⟨⟨485678923,2004970383⟩,⟨2138393975,1569796150⟩⟩],![⟨⟨173554512,316031088⟩,⟨772224005,927712359⟩⟩,⟨⟨1188494642,1970827390⟩,⟨1357993428,1678685915⟩⟩]]
theorem First07EncodeSlot0 : MixedLeafEncoding.encodeC1Slot (First07C1 0) = octets [18,18,103,49,211,80,146,87,103,25,204,87,180,233,132,23,196,196,66,64,56,196,45,60,14,134,211,91,81,123,8,100,202,111,100,62,143,127,168,99,163,133,10,44,1,4,76,99,157,227,114,73,23,137,11,60,94,105,133,109,182,172,208,53,212,101,20,126,24,200,140,81,219,94,57,65,152,149,5,51,140,145,57,84,59,8,105,33,163,32,217,1,175,156,86,93,9,251,220,78,110,201,3,57,243,82,230,72,58,81,84,38,10,159,179,47,9,144,73,36] := by rfl
theorem First07EncodeSlot1 : MixedLeafEncoding.encodeC1Slot (First07C1 1) = octets [117,2,228,82,122,239,114,48,138,16,109,39,60,245,248,94,52,101,17,74,2,35,15,63,188,16,54,65,175,120,10,18,233,208,212,108,25,49,154,100,227,167,232,72,215,53,9,123,142,245,86,90,94,88,87,106,17,9,244,7,97,77,25,12,168,195,86,23,254,36,144,91,126,133,91,82,99,160,108,119,90,138,69,125,193,248,18,107,42,44,141,99,42,31,171,106,246,169,38,88,40,12,94,41,210,202,76,103,32,249,159,77,132,172,7,122,204,94,148,40] := by rfl
theorem First07EncodeSlot2 : MixedLeafEncoding.encodeC1Slot (First07C1 2) = octets [126,226,192,32,212,127,47,87,216,182,38,91,76,207,149,76,154,98,83,101,98,186,179,93,104,126,201,8,154,104,86,94,57,78,123,72,162,207,139,72,46,94,106,16,19,28,8,95,55,235,38,32,249,80,5,70,111,133,225,111,226,150,126,62,234,236,164,82,191,215,102,42,128,113,135,122,34,187,54,85,255,69,81,88,234,255,214,33,237,104,40,54,72,19,130,15,82,30,167,91,8,79,221,0,16,0,199,112,247,50,173,23,54,65,146,117,235,40,214,45] := by rfl
theorem First07EncodeSlot3 : MixedLeafEncoding.encodeC1Slot (First07C1 3) = octets [100,100,0,126,81,212,221,110,133,32,145,84,40,234,167,99,127,179,53,122,202,28,104,80,148,157,71,119,11,30,54,30,109,220,45,104,61,167,82,73,19,123,83,28,72,60,113,89,41,164,159,43,47,114,184,68,90,222,214,69,75,224,206,102,187,7,190,31,11,93,57,108,193,186,24,23,230,183,199,123,156,50,28,80,203,20,226,37,42,207,211,119,230,27,125,15,5,120,133,31,133,41,202,65,130,105,218,111,35,248,139,122,107,28,170,115,154,121,2,14] := by rfl
theorem First07Selected0 : selectedPosition pinnedQueries 0 202807 = some 7 := by rfl
theorem First07Packed0 : packed pinnedParsed pinnedQueries 0 202807 = some (slice proofBytes 15879 480) := by
  exact packed_first_selected _ _ 0 202807 7 (by omega) First07Selected0
theorem First07Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 15879 480) = some First07C1 := by
  rw [leaf0_7Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  change MixedLeafEncoding.encodeC1Slot (First07C1 0) ++ (MixedLeafEncoding.encodeC1Slot (First07C1 1) ++ (MixedLeafEncoding.encodeC1Slot (First07C1 2) ++ (MixedLeafEncoding.encodeC1Slot (First07C1 3) ++ []))) = _
  rw [First07EncodeSlot0,First07EncodeSlot1,First07EncodeSlot2,First07EncodeSlot3]
  apply eq_from_slices 8 64 _ _ (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega) (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega)
  intro k hk
  interval_cases k
  all_goals simp only [slice,List.drop_append,List.take_append,take_octets,drop_octets,nil_octets,octets_length,List.length_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.drop_nil,List.take_succ_cons,List.take_zero,List.take_nil,List.nil_append,List.append_nil,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul] <;> rfl
theorem First07Selected1 : selectedPosition pinnedQueries 1 202807 = some 7 := by rfl
theorem First07Packed1 : packed pinnedParsed pinnedQueries 1 202807 = some (slice proofBytes 16359 128) := by
  exact packed_first_selected _ _ 1 202807 7 (by omega) First07Selected1
theorem First07Decode1 : MixedLeafDecoder.decodeC2 (slice proofBytes 16359 128) = some First07C2 := by
  rw [leaf1_7Payload]
  apply (MixedLeafDecoder.decodeC2_eq_some_iff _ _).mpr
  rfl
def First07Slot0 : Fin 29 → WideExact := ![(word 828838418 0 0 0 0 0 0 0),(word 1469206739 0 0 0 0 0 0 0),(word 1472993639 0 0 0 0 0 0 0),(word 394586548 0 0 0 0 0 0 0),(word 1078117572 0 0 0 0 0 0 0),(word 1009632312 0 0 0 0 0 0 0),(word 1540589070 0 0 0 0 0 0 0),(word 1678277457 0 0 0 0 0 0 0),(word 1046769610 0 0 0 0 0 0 0),(word 1671987087 0 0 0 0 0 0 0),(word 738887075 0 0 0 0 0 0 0),(word 1665926145 0 0 0 0 0 0 0),(word 1232266141 0 0 0 0 0 0 0),(word 1007388951 0 0 0 0 0 0 0),(word 1837459806 0 0 0 0 0 0 0),(word 902868150 0 0 0 0 0 0 0),(word 2115266004 0 0 0 0 0 0 0),(word 1368180760 0 0 0 0 0 0 0),(word 1094278875 0 0 0 0 0 0 0),(word 856003992 0 0 0 0 0 0 0),(word 1413058956 0 0 0 0 0 0 0),(word 560531515 0 0 0 0 0 0 0),(word 31006883 0 0 0 0 0 0 0),(word 1565957295 0 0 0 0 0 0 0),(word 1323105033 0 0 0 0 0 0 0),(word 956549486 0 0 0 0 0 0 0),(word 1103260462 1667007208 104314118 1462680127 0 0 0 0),(word 972461124 1476501911 1641389186 653958404 0 0 0 0),(word 1223054067 643060026 800300810 608800777 0 0 0 0)]
theorem First07Word0 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨202807,by omega⟩ : Fin 262144) 0)) = First07Slot0 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First07Packed0 First07Packed1 First07Decode0 First07Decode1 0]
  funext l
  fin_cases l <;> rfl
def First07Slot1 : Fin 29 → WideExact := ![(word 1390674549 0 0 0 0 0 0 0),(word 812838778 0 0 0 0 0 0 0),(word 661459082 0 0 0 0 0 0 0),(word 1593374012 0 0 0 0 0 0 0),(word 1242654004 0 0 0 0 0 0 0),(word 1057956610 0 0 0 0 0 0 0),(word 1094062268 0 0 0 0 0 0 0),(word 302676143 0 0 0 0 0 0 0),(word 1825886441 0 0 0 0 0 0 0),(word 1687826713 0 0 0 0 0 0 0),(word 1223206883 0 0 0 0 0 0 0),(word 2064201175 0 0 0 0 0 0 0),(word 1515648398 0 0 0 0 0 0 0),(word 1784109150 0 0 0 0 0 0 0),(word 133433617 0 0 0 0 0 0 0),(word 202984801 0 0 0 0 0 0 0),(word 391562152 0 0 0 0 0 0 0),(word 1536173310 0 0 0 0 0 0 0),(word 1381729662 0 0 0 0 0 0 0),(word 2003607651 0 0 0 0 0 0 0),(word 2101709402 0 0 0 0 0 0 0),(word 1796405441 0 0 0 0 0 0 0),(word 1670196266 0 0 0 0 0 0 0),(word 1789599530 0 0 0 0 0 0 0),(word 1478928886 0 0 0 0 0 0 0),(word 694029352 0 0 0 0 0 0 0),(word 2012008267 1163804085 1835487455 1433745306 0 0 0 0),(word 1331148002 1021013457 766546632 1682930582 0 0 0 0),(word 1733085906 1302329632 2047323268 680812236 0 0 0 0)]
theorem First07Word1 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨202807,by omega⟩ : Fin 262144) 1)) = First07Slot1 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First07Packed0 First07Packed1 First07Decode0 First07Decode1 1]
  funext l
  fin_cases l <;> rfl
def First07Slot2 : Fin 29 → WideExact := ![(word 549511806 0 0 0 0 0 0 0),(word 1462730708 0 0 0 0 0 0 0),(word 1529263832 0 0 0 0 0 0 0),(word 1284886348 0 0 0 0 0 0 0),(word 1699963546 0 0 0 0 0 0 0),(word 1572059746 0 0 0 0 0 0 0),(word 147422824 0 0 0 0 0 0 0),(word 1582721178 0 0 0 0 0 0 0),(word 1216040505 0 0 0 0 0 0 0),(word 1217122210 0 0 0 0 0 0 0),(word 275406382 0 0 0 0 0 0 0),(word 1594366995 0 0 0 0 0 0 0),(word 539421495 0 0 0 0 0 0 0),(word 1174753529 0 0 0 0 0 0 0),(word 1877050735 0 0 0 0 0 0 0),(word 1048483554 0 0 0 0 0 0 0),(word 1386540266 0 0 0 0 0 0 0),(word 711382975 0 0 0 0 0 0 0),(word 2055696768 0 0 0 0 0 0 0),(word 1429650210 0 0 0 0 0 0 0),(word 1481721343 0 0 0 0 0 0 0),(word 567738346 0 0 0 0 0 0 0),(word 908617965 0 0 0 0 0 0 0),(word 260182856 0 0 0 0 0 0 0),(word 1537678930 0 0 0 0 0 0 0),(word 14503688 0 0 0 0 0 0 0),(word 392013790 305962221 750893099 652882107 0 0 0 0),(word 485678923 2004970383 2138393975 1569796150 0 0 0 0),(word 1892089872 397226743 1972519222 769009899 0 0 0 0)]
theorem First07Word2 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨202807,by omega⟩ : Fin 262144) 2)) = First07Slot2 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First07Packed0 First07Packed1 First07Decode0 First07Decode1 2]
  funext l
  fin_cases l <;> rfl
def First07Slot3 : Fin 29 → WideExact := ![(word 2113954916 0 0 0 0 0 0 0),(word 1860031569 0 0 0 0 0 0 0),(word 1418797189 0 0 0 0 0 0 0),(word 1671948840 0 0 0 0 0 0 0),(word 2050339711 0 0 0 0 0 0 0),(word 1349000394 0 0 0 0 0 0 0),(word 2001182100 0 0 0 0 0 0 0),(word 506863115 0 0 0 0 0 0 0),(word 1747836013 0 0 0 0 0 0 0),(word 1230153533 0 0 0 0 0 0 0),(word 475233043 0 0 0 0 0 0 0),(word 1500593224 0 0 0 0 0 0 0),(word 731882537 0 0 0 0 0 0 0),(word 1152938543 0 0 0 0 0 0 0),(word 1171709530 0 0 0 0 0 0 0),(word 1724833867 0 0 0 0 0 0 0),(word 532547515 0 0 0 0 0 0 0),(word 1815698699 0 0 0 0 0 0 0),(word 387496641 0 0 0 0 0 0 0),(word 2076686310 0 0 0 0 0 0 0),(word 1344025244 0 0 0 0 0 0 0),(word 635573451 0 0 0 0 0 0 0),(word 2010369834 0 0 0 0 0 0 0),(word 259857382 0 0 0 0 0 0 0),(word 528840709 0 0 0 0 0 0 0),(word 1103767941 0 0 0 0 0 0 0),(word 173554512 316031088 772224005 927712359 0 0 0 0),(word 1188494642 1970827390 1357993428 1678685915 0 0 0 0),(word 1876584834 2055993379 1940528235 235043226 0 0 0 0)]
theorem First07Word3 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨202807,by omega⟩ : Fin 262144) 3)) = First07Slot3 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First07Packed0 First07Packed1 First07Decode0 First07Decode1 3]
  funext l
  fin_cases l <;> rfl
#print axioms First07Decode0
#print axioms First07Decode1
#print axioms First07Word0
#print axioms First07Word1
#print axioms First07Word2
#print axioms First07Word3
end AspisRefine.PinnedArithmetic
