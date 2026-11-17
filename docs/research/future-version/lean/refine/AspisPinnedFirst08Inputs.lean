import AspisPinnedTree0LeafGroup04
import AspisPinnedTree1LeafGroup04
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
def First08C1 : MixedLeafEncoding.C1 := ![(![519464551,1396577103,1718335123,1255561643,957984210,128890643,288126175,290740876,57423413,315573845,453980343,1062896350,106969295,894099824,1511929151,2008134935,129016005,742912649,1689359138,424727571,366924235,487007170,995851605,1358652453,880649847,1962660720],⟨⟨863284573,291736793⟩,⟨1666736321,1152038034⟩⟩),(![96829227,397779183,1581872574,972556119,612579337,1191419183,408754040,123635791,1936581749,2001017979,471641967,1640973986,2075585101,1515124934,1447139815,1874789139,2020069673,2066177436,1549270986,1327813916,677769254,263468915,797621439,1273532538,945715193,1677246154],⟨⟨1923167887,119551639⟩,⟨792472640,1674301555⟩⟩),(![349487116,717881164,821986960,282886009,902730131,634041339,1278712938,1937792680,1495969200,369884598,182499269,1374438426,881185017,1374582163,1255906778,177778493,2015320825,276462556,963544420,1146996030,940612423,1975848335,1440460536,1383048235,760826532,404591443],⟨⟨1550474244,1819467714⟩,⟨1527154337,1356394705⟩⟩),(![882015427,1711323710,775970867,1101804586,2115398419,972441895,1578206945,1748453624,1973481516,1613503305,2050812620,1348633126,1053396465,2100279698,538583236,1256124918,476411938,1833602263,2089855618,1364820801,1325687677,1299501752,401713399,1460265112,759640923,1491963469],⟨⟨1901329684,305165812⟩,⟨548324297,170391570⟩⟩)]
def First08C2 : MixedLeafEncoding.C2 := ![![⟨⟨894294545,1680666715⟩,⟨264666759,1947349780⟩⟩,⟨⟨1833096448,52724632⟩,⟨1867705354,479711935⟩⟩],![⟨⟨1343050889,897593945⟩,⟨1344964697,345775777⟩⟩,⟨⟨1821211050,1869805116⟩,⟨959205297,343897367⟩⟩],![⟨⟨1900489862,518135752⟩,⟨1260823315,114644023⟩⟩,⟨⟨474729380,1505645621⟩,⟨1104110258,234898526⟩⟩],![⟨⟨94727835,1476273833⟩,⟨1644292593,450306263⟩⟩,⟨⟨141755417,1193630140⟩,⟨364616131,1113997174⟩⟩]]
theorem First08EncodeSlot0 : MixedLeafEncoding.encodeC1Slot (First08C1 0) = octets [103,102,246,30,79,19,62,83,147,182,107,102,171,89,214,74,210,173,25,57,19,183,174,7,223,116,44,17,140,90,84,17,53,54,108,3,85,70,207,18,183,48,15,27,222,130,90,63,207,56,96,6,112,225,74,53,63,53,30,90,23,181,177,119,197,160,176,7,137,242,71,44,34,147,177,100,19,212,80,25,203,209,222,21,194,35,7,29,85,125,91,59,37,100,251,80,119,166,125,52,112,211,251,116,93,173,116,51,217,140,99,17,193,96,88,99,146,180,170,68] := by rfl
theorem First08EncodeSlot1 : MixedLeafEncoding.encodeC1Slot (First08C1 1) = octets [43,127,197,5,239,160,181,23,190,117,73,94,87,7,248,57,9,56,131,36,47,157,3,71,120,23,93,24,79,136,94,7,117,228,109,115,123,28,69,119,111,175,28,28,162,70,207,97,77,234,182,123,198,248,78,90,231,153,65,86,19,3,191,111,41,209,103,120,156,93,39,123,202,255,87,92,28,213,36,79,38,240,101,40,115,55,180,15,191,188,138,47,122,144,232,75,249,119,94,56,202,190,248,99,143,54,161,114,151,54,32,7,64,44,60,47,115,208,203,99] := by rfl
theorem First08EncodeSlot2 : MixedLeafEncoding.encodeC1Slot (First08C1 2) = octets [12,192,212,20,76,255,201,42,144,134,254,48,121,127,220,16,147,145,206,53,251,179,202,37,106,156,55,76,168,94,128,115,176,173,42,89,182,253,11,22,197,183,224,10,26,68,236,81,249,208,133,52,147,117,238,81,218,157,219,74,61,175,152,10,249,90,31,120,220,123,122,16,100,133,110,57,62,197,93,68,71,155,16,56,143,13,197,117,248,174,219,85,43,164,111,82,164,74,89,45,83,147,29,24,4,92,106,92,194,223,114,108,161,134,6,91,209,240,216,80] := by rfl
theorem First08EncodeSlot3 : MixedLeafEncoding.encodeC1Slot (First08C1 3) = octets [195,124,146,52,62,186,0,102,51,96,64,46,42,52,172,65,19,107,22,126,39,73,246,57,225,134,17,94,248,72,55,104,44,240,160,117,73,27,44,96,204,234,60,122,38,130,98,80,241,141,201,62,146,185,47,125,196,32,26,32,246,241,222,74,34,120,101,28,215,140,74,109,130,170,144,124,65,131,89,81,125,99,4,79,184,210,116,77,247,168,241,23,152,224,9,87,91,51,71,45,77,142,237,88,20,253,83,113,244,117,48,18,201,195,174,32,18,248,39,10] := by rfl
theorem First08Selected0 : selectedPosition pinnedQueries 0 236470 = some 8 := by rfl
theorem First08Packed0 : packed pinnedParsed pinnedQueries 0 236470 = some (slice proofBytes 16711 480) := by
  exact packed_first_selected _ _ 0 236470 8 (by omega) First08Selected0
theorem First08Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 16711 480) = some First08C1 := by
  rw [leaf0_8Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  change MixedLeafEncoding.encodeC1Slot (First08C1 0) ++ (MixedLeafEncoding.encodeC1Slot (First08C1 1) ++ (MixedLeafEncoding.encodeC1Slot (First08C1 2) ++ (MixedLeafEncoding.encodeC1Slot (First08C1 3) ++ []))) = _
  rw [First08EncodeSlot0,First08EncodeSlot1,First08EncodeSlot2,First08EncodeSlot3]
  apply eq_from_slices 8 64 _ _ (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega) (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega)
  intro k hk
  interval_cases k
  all_goals simp only [slice,List.drop_append,List.take_append,take_octets,drop_octets,nil_octets,octets_length,List.length_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.drop_nil,List.take_succ_cons,List.take_zero,List.take_nil,List.nil_append,List.append_nil,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul] <;> rfl
theorem First08Selected1 : selectedPosition pinnedQueries 1 236470 = some 8 := by rfl
theorem First08Packed1 : packed pinnedParsed pinnedQueries 1 236470 = some (slice proofBytes 17191 128) := by
  exact packed_first_selected _ _ 1 236470 8 (by omega) First08Selected1
theorem First08Decode1 : MixedLeafDecoder.decodeC2 (slice proofBytes 17191 128) = some First08C2 := by
  rw [leaf1_8Payload]
  apply (MixedLeafDecoder.decodeC2_eq_some_iff _ _).mpr
  rfl
def First08Slot0 : Fin 29 → WideExact := ![(word 519464551 0 0 0 0 0 0 0),(word 1396577103 0 0 0 0 0 0 0),(word 1718335123 0 0 0 0 0 0 0),(word 1255561643 0 0 0 0 0 0 0),(word 957984210 0 0 0 0 0 0 0),(word 128890643 0 0 0 0 0 0 0),(word 288126175 0 0 0 0 0 0 0),(word 290740876 0 0 0 0 0 0 0),(word 57423413 0 0 0 0 0 0 0),(word 315573845 0 0 0 0 0 0 0),(word 453980343 0 0 0 0 0 0 0),(word 1062896350 0 0 0 0 0 0 0),(word 106969295 0 0 0 0 0 0 0),(word 894099824 0 0 0 0 0 0 0),(word 1511929151 0 0 0 0 0 0 0),(word 2008134935 0 0 0 0 0 0 0),(word 129016005 0 0 0 0 0 0 0),(word 742912649 0 0 0 0 0 0 0),(word 1689359138 0 0 0 0 0 0 0),(word 424727571 0 0 0 0 0 0 0),(word 366924235 0 0 0 0 0 0 0),(word 487007170 0 0 0 0 0 0 0),(word 995851605 0 0 0 0 0 0 0),(word 1358652453 0 0 0 0 0 0 0),(word 880649847 0 0 0 0 0 0 0),(word 1962660720 0 0 0 0 0 0 0),(word 894294545 1680666715 264666759 1947349780 0 0 0 0),(word 1833096448 52724632 1867705354 479711935 0 0 0 0),(word 863284573 291736793 1666736321 1152038034 0 0 0 0)]
theorem First08Word0 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨236470,by omega⟩ : Fin 262144) 0)) = First08Slot0 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First08Packed0 First08Packed1 First08Decode0 First08Decode1 0]
  funext l
  fin_cases l <;> rfl
def First08Slot1 : Fin 29 → WideExact := ![(word 96829227 0 0 0 0 0 0 0),(word 397779183 0 0 0 0 0 0 0),(word 1581872574 0 0 0 0 0 0 0),(word 972556119 0 0 0 0 0 0 0),(word 612579337 0 0 0 0 0 0 0),(word 1191419183 0 0 0 0 0 0 0),(word 408754040 0 0 0 0 0 0 0),(word 123635791 0 0 0 0 0 0 0),(word 1936581749 0 0 0 0 0 0 0),(word 2001017979 0 0 0 0 0 0 0),(word 471641967 0 0 0 0 0 0 0),(word 1640973986 0 0 0 0 0 0 0),(word 2075585101 0 0 0 0 0 0 0),(word 1515124934 0 0 0 0 0 0 0),(word 1447139815 0 0 0 0 0 0 0),(word 1874789139 0 0 0 0 0 0 0),(word 2020069673 0 0 0 0 0 0 0),(word 2066177436 0 0 0 0 0 0 0),(word 1549270986 0 0 0 0 0 0 0),(word 1327813916 0 0 0 0 0 0 0),(word 677769254 0 0 0 0 0 0 0),(word 263468915 0 0 0 0 0 0 0),(word 797621439 0 0 0 0 0 0 0),(word 1273532538 0 0 0 0 0 0 0),(word 945715193 0 0 0 0 0 0 0),(word 1677246154 0 0 0 0 0 0 0),(word 1343050889 897593945 1344964697 345775777 0 0 0 0),(word 1821211050 1869805116 959205297 343897367 0 0 0 0),(word 1923167887 119551639 792472640 1674301555 0 0 0 0)]
theorem First08Word1 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨236470,by omega⟩ : Fin 262144) 1)) = First08Slot1 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First08Packed0 First08Packed1 First08Decode0 First08Decode1 1]
  funext l
  fin_cases l <;> rfl
def First08Slot2 : Fin 29 → WideExact := ![(word 349487116 0 0 0 0 0 0 0),(word 717881164 0 0 0 0 0 0 0),(word 821986960 0 0 0 0 0 0 0),(word 282886009 0 0 0 0 0 0 0),(word 902730131 0 0 0 0 0 0 0),(word 634041339 0 0 0 0 0 0 0),(word 1278712938 0 0 0 0 0 0 0),(word 1937792680 0 0 0 0 0 0 0),(word 1495969200 0 0 0 0 0 0 0),(word 369884598 0 0 0 0 0 0 0),(word 182499269 0 0 0 0 0 0 0),(word 1374438426 0 0 0 0 0 0 0),(word 881185017 0 0 0 0 0 0 0),(word 1374582163 0 0 0 0 0 0 0),(word 1255906778 0 0 0 0 0 0 0),(word 177778493 0 0 0 0 0 0 0),(word 2015320825 0 0 0 0 0 0 0),(word 276462556 0 0 0 0 0 0 0),(word 963544420 0 0 0 0 0 0 0),(word 1146996030 0 0 0 0 0 0 0),(word 940612423 0 0 0 0 0 0 0),(word 1975848335 0 0 0 0 0 0 0),(word 1440460536 0 0 0 0 0 0 0),(word 1383048235 0 0 0 0 0 0 0),(word 760826532 0 0 0 0 0 0 0),(word 404591443 0 0 0 0 0 0 0),(word 1900489862 518135752 1260823315 114644023 0 0 0 0),(word 474729380 1505645621 1104110258 234898526 0 0 0 0),(word 1550474244 1819467714 1527154337 1356394705 0 0 0 0)]
theorem First08Word2 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨236470,by omega⟩ : Fin 262144) 2)) = First08Slot2 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First08Packed0 First08Packed1 First08Decode0 First08Decode1 2]
  funext l
  fin_cases l <;> rfl
def First08Slot3 : Fin 29 → WideExact := ![(word 882015427 0 0 0 0 0 0 0),(word 1711323710 0 0 0 0 0 0 0),(word 775970867 0 0 0 0 0 0 0),(word 1101804586 0 0 0 0 0 0 0),(word 2115398419 0 0 0 0 0 0 0),(word 972441895 0 0 0 0 0 0 0),(word 1578206945 0 0 0 0 0 0 0),(word 1748453624 0 0 0 0 0 0 0),(word 1973481516 0 0 0 0 0 0 0),(word 1613503305 0 0 0 0 0 0 0),(word 2050812620 0 0 0 0 0 0 0),(word 1348633126 0 0 0 0 0 0 0),(word 1053396465 0 0 0 0 0 0 0),(word 2100279698 0 0 0 0 0 0 0),(word 538583236 0 0 0 0 0 0 0),(word 1256124918 0 0 0 0 0 0 0),(word 476411938 0 0 0 0 0 0 0),(word 1833602263 0 0 0 0 0 0 0),(word 2089855618 0 0 0 0 0 0 0),(word 1364820801 0 0 0 0 0 0 0),(word 1325687677 0 0 0 0 0 0 0),(word 1299501752 0 0 0 0 0 0 0),(word 401713399 0 0 0 0 0 0 0),(word 1460265112 0 0 0 0 0 0 0),(word 759640923 0 0 0 0 0 0 0),(word 1491963469 0 0 0 0 0 0 0),(word 94727835 1476273833 1644292593 450306263 0 0 0 0),(word 141755417 1193630140 364616131 1113997174 0 0 0 0),(word 1901329684 305165812 548324297 170391570 0 0 0 0)]
theorem First08Word3 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨236470,by omega⟩ : Fin 262144) 3)) = First08Slot3 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First08Packed0 First08Packed1 First08Decode0 First08Decode1 3]
  funext l
  fin_cases l <;> rfl
#print axioms First08Decode0
#print axioms First08Decode1
#print axioms First08Word0
#print axioms First08Word1
#print axioms First08Word2
#print axioms First08Word3
end AspisRefine.PinnedArithmetic
