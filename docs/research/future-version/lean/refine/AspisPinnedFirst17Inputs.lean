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
def First17C1 : MixedLeafEncoding.C1 := ![(![1892452958,1343186871,1991455636,498616169,1897498955,358992020,532824462,605912285,2101541778,2118646835,1602476700,959982211,1557579884,1500641773,397543496,1020945615,1086402525,1555704644,1543498072,122191362,524206374,401165036,33726594,629241740,551400353,95023992],⟨⟨963612614,1179476545⟩,⟨1252277694,1284528634⟩⟩),(![1666457350,393796214,142074101,1745153805,688186521,1529072445,827068176,313130730,199588233,246995990,858624345,2043143849,2005682699,1827755635,1012944641,1086288831,723619943,1220636685,1587304593,1386982656,711230981,1030230494,1461154306,1340998309,1711159581,1827702948],⟨⟨443087889,1841385803⟩,⟨418486102,1459060308⟩⟩),(![1361394725,1439076381,1764073861,1620676889,530293018,2101833671,297236573,398272229,451161670,1134740955,938125964,1144995850,603699104,934593904,1598571477,2052095053,802600887,542011438,1343625202,1133105863,1135194221,2071524982,1005248891,1236977645,1992935409,995944427],⟨⟨846349692,1332796403⟩,⟨328165794,1968910903⟩⟩),(![1587939157,2120861929,820106421,344115852,2058134219,2045431275,2094140032,1535254783,978129856,270870160,502060794,1436636867,688813085,1507408204,1112822964,643878920,33187267,2134852982,1789839197,1192004663,1841030544,666626066,131680061,700354862,1495118490,2118933114],⟨⟨610222741,1182364164⟩,⟨867337243,529212590⟩⟩)]
def First17C2 : MixedLeafEncoding.C2 := ![![⟨⟨628316841,1228335938⟩,⟨776928740,57401117⟩⟩,⟨⟨1734869244,1519433231⟩,⟨1071417977,1951649294⟩⟩],![⟨⟨2130190425,68005543⟩,⟨1390234285,2027187040⟩⟩,⟨⟨1032868898,1054354247⟩,⟨1630638564,2062621960⟩⟩],![⟨⟨394558695,1184947604⟩,⟨26233988,111207150⟩⟩,⟨⟨184822852,230990892⟩,⟨1625434710,926032151⟩⟩],![⟨⟨1130213445,1333200925⟩,⟨1959453201,873677781⟩⟩,⟨⟨507430708,769670277⟩,⟨1160040924,821456939⟩⟩]]
theorem First17EncodeSlot0 : MixedLeafEncoding.encodeC1Slot (First17C1 0) = octets [94,138,204,112,183,103,15,80,148,51,179,118,105,71,184,29,75,137,25,113,148,200,101,21,142,65,194,31,221,124,29,36,146,251,66,125,51,252,71,126,156,218,131,95,131,42,56,57,108,200,214,92,237,249,113,89,72,8,178,23,207,100,218,60,221,47,193,64,68,43,186,92,88,233,255,91,2,126,72,7,38,193,62,31,236,74,233,23,130,160,2,2,140,119,129,37,161,179,221,32,120,243,169,5,198,143,111,57,65,98,77,70,190,61,164,74,250,89,144,76] := by rfl
theorem First17EncodeSlot1 : MixedLeafEncoding.encodeC1Slot (First17C1 1) = octets [6,31,84,99,118,218,120,23,245,224,119,8,13,239,4,104,153,228,4,41,61,203,35,91,16,15,76,49,234,254,169,18,137,121,229,11,22,220,184,14,89,145,45,51,169,230,199,121,11,74,140,119,115,86,241,108,1,79,96,60,191,115,191,64,103,144,33,43,13,112,193,72,145,88,156,94,0,173,171,82,5,134,100,42,222,17,104,61,2,114,23,87,165,2,238,79,29,57,254,101,164,136,240,108,17,252,104,26,75,81,193,109,86,151,241,24,84,126,247,86] := by rfl
theorem First17EncodeSlot2 : MixedLeafEncoding.encodeC1Slot (First17C1 2) = octets [37,60,37,81,29,144,198,85,133,161,37,105,25,145,153,96,26,161,155,31,199,111,71,125,93,120,183,17,229,38,189,23,70,46,228,26,219,197,162,67,140,170,234,55,10,64,63,68,160,183,251,35,112,197,180,55,213,67,72,95,77,124,80,122,183,183,214,47,46,112,78,32,242,23,22,80,199,210,137,67,109,176,169,67,118,246,120,123,123,225,234,59,237,199,186,73,241,199,201,118,235,231,92,59,124,69,114,50,243,219,112,79,162,105,143,19,55,50,91,117] := by rfl
theorem First17EncodeSlot3 : MixedLeafEncoding.encodeC1Slot (First17C1 3) = octets [85,7,166,94,233,200,105,126,181,212,225,48,140,202,130,20,203,162,172,122,235,205,234,121,128,10,210,124,255,32,130,91,192,19,77,58,144,38,37,16,250,214,236,29,195,86,161,85,29,116,14,41,76,57,217,89,180,84,84,66,8,208,96,38,195,101,250,1,118,69,63,127,93,199,174,106,55,140,12,71,144,229,187,109,18,232,187,39,61,71,217,7,46,145,190,41,154,178,29,89,122,90,76,126,149,66,95,36,4,114,121,70,27,132,178,51,174,36,139,31] := by rfl
theorem First17Selected0 : selectedPosition pinnedQueries 0 58591 = some 17 := by rfl
theorem First17Packed0 : packed pinnedParsed pinnedQueries 0 58591 = some (slice proofBytes 24199 480) := by
  exact packed_first_selected _ _ 0 58591 17 (by omega) First17Selected0
theorem First17Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 24199 480) = some First17C1 := by
  rw [leaf0_17Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  change MixedLeafEncoding.encodeC1Slot (First17C1 0) ++ (MixedLeafEncoding.encodeC1Slot (First17C1 1) ++ (MixedLeafEncoding.encodeC1Slot (First17C1 2) ++ (MixedLeafEncoding.encodeC1Slot (First17C1 3) ++ []))) = _
  rw [First17EncodeSlot0,First17EncodeSlot1,First17EncodeSlot2,First17EncodeSlot3]
  apply eq_from_slices 8 64 _ _ (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega) (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega)
  intro k hk
  interval_cases k
  all_goals simp only [slice,List.drop_append,List.take_append,take_octets,drop_octets,nil_octets,octets_length,List.length_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.drop_nil,List.take_succ_cons,List.take_zero,List.take_nil,List.nil_append,List.append_nil,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul] <;> rfl
theorem First17Selected1 : selectedPosition pinnedQueries 1 58591 = some 17 := by rfl
theorem First17Packed1 : packed pinnedParsed pinnedQueries 1 58591 = some (slice proofBytes 24679 128) := by
  exact packed_first_selected _ _ 1 58591 17 (by omega) First17Selected1
theorem First17Decode1 : MixedLeafDecoder.decodeC2 (slice proofBytes 24679 128) = some First17C2 := by
  rw [leaf1_17Payload]
  apply (MixedLeafDecoder.decodeC2_eq_some_iff _ _).mpr
  rfl
def First17Slot0 : Fin 29 → WideExact := ![(word 1892452958 0 0 0 0 0 0 0),(word 1343186871 0 0 0 0 0 0 0),(word 1991455636 0 0 0 0 0 0 0),(word 498616169 0 0 0 0 0 0 0),(word 1897498955 0 0 0 0 0 0 0),(word 358992020 0 0 0 0 0 0 0),(word 532824462 0 0 0 0 0 0 0),(word 605912285 0 0 0 0 0 0 0),(word 2101541778 0 0 0 0 0 0 0),(word 2118646835 0 0 0 0 0 0 0),(word 1602476700 0 0 0 0 0 0 0),(word 959982211 0 0 0 0 0 0 0),(word 1557579884 0 0 0 0 0 0 0),(word 1500641773 0 0 0 0 0 0 0),(word 397543496 0 0 0 0 0 0 0),(word 1020945615 0 0 0 0 0 0 0),(word 1086402525 0 0 0 0 0 0 0),(word 1555704644 0 0 0 0 0 0 0),(word 1543498072 0 0 0 0 0 0 0),(word 122191362 0 0 0 0 0 0 0),(word 524206374 0 0 0 0 0 0 0),(word 401165036 0 0 0 0 0 0 0),(word 33726594 0 0 0 0 0 0 0),(word 629241740 0 0 0 0 0 0 0),(word 551400353 0 0 0 0 0 0 0),(word 95023992 0 0 0 0 0 0 0),(word 628316841 1228335938 776928740 57401117 0 0 0 0),(word 1734869244 1519433231 1071417977 1951649294 0 0 0 0),(word 963612614 1179476545 1252277694 1284528634 0 0 0 0)]
theorem First17Word0 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨58591,by omega⟩ : Fin 262144) 0)) = First17Slot0 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First17Packed0 First17Packed1 First17Decode0 First17Decode1 0]
  funext l
  fin_cases l <;> rfl
def First17Slot1 : Fin 29 → WideExact := ![(word 1666457350 0 0 0 0 0 0 0),(word 393796214 0 0 0 0 0 0 0),(word 142074101 0 0 0 0 0 0 0),(word 1745153805 0 0 0 0 0 0 0),(word 688186521 0 0 0 0 0 0 0),(word 1529072445 0 0 0 0 0 0 0),(word 827068176 0 0 0 0 0 0 0),(word 313130730 0 0 0 0 0 0 0),(word 199588233 0 0 0 0 0 0 0),(word 246995990 0 0 0 0 0 0 0),(word 858624345 0 0 0 0 0 0 0),(word 2043143849 0 0 0 0 0 0 0),(word 2005682699 0 0 0 0 0 0 0),(word 1827755635 0 0 0 0 0 0 0),(word 1012944641 0 0 0 0 0 0 0),(word 1086288831 0 0 0 0 0 0 0),(word 723619943 0 0 0 0 0 0 0),(word 1220636685 0 0 0 0 0 0 0),(word 1587304593 0 0 0 0 0 0 0),(word 1386982656 0 0 0 0 0 0 0),(word 711230981 0 0 0 0 0 0 0),(word 1030230494 0 0 0 0 0 0 0),(word 1461154306 0 0 0 0 0 0 0),(word 1340998309 0 0 0 0 0 0 0),(word 1711159581 0 0 0 0 0 0 0),(word 1827702948 0 0 0 0 0 0 0),(word 2130190425 68005543 1390234285 2027187040 0 0 0 0),(word 1032868898 1054354247 1630638564 2062621960 0 0 0 0),(word 443087889 1841385803 418486102 1459060308 0 0 0 0)]
theorem First17Word1 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨58591,by omega⟩ : Fin 262144) 1)) = First17Slot1 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First17Packed0 First17Packed1 First17Decode0 First17Decode1 1]
  funext l
  fin_cases l <;> rfl
def First17Slot2 : Fin 29 → WideExact := ![(word 1361394725 0 0 0 0 0 0 0),(word 1439076381 0 0 0 0 0 0 0),(word 1764073861 0 0 0 0 0 0 0),(word 1620676889 0 0 0 0 0 0 0),(word 530293018 0 0 0 0 0 0 0),(word 2101833671 0 0 0 0 0 0 0),(word 297236573 0 0 0 0 0 0 0),(word 398272229 0 0 0 0 0 0 0),(word 451161670 0 0 0 0 0 0 0),(word 1134740955 0 0 0 0 0 0 0),(word 938125964 0 0 0 0 0 0 0),(word 1144995850 0 0 0 0 0 0 0),(word 603699104 0 0 0 0 0 0 0),(word 934593904 0 0 0 0 0 0 0),(word 1598571477 0 0 0 0 0 0 0),(word 2052095053 0 0 0 0 0 0 0),(word 802600887 0 0 0 0 0 0 0),(word 542011438 0 0 0 0 0 0 0),(word 1343625202 0 0 0 0 0 0 0),(word 1133105863 0 0 0 0 0 0 0),(word 1135194221 0 0 0 0 0 0 0),(word 2071524982 0 0 0 0 0 0 0),(word 1005248891 0 0 0 0 0 0 0),(word 1236977645 0 0 0 0 0 0 0),(word 1992935409 0 0 0 0 0 0 0),(word 995944427 0 0 0 0 0 0 0),(word 394558695 1184947604 26233988 111207150 0 0 0 0),(word 184822852 230990892 1625434710 926032151 0 0 0 0),(word 846349692 1332796403 328165794 1968910903 0 0 0 0)]
theorem First17Word2 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨58591,by omega⟩ : Fin 262144) 2)) = First17Slot2 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First17Packed0 First17Packed1 First17Decode0 First17Decode1 2]
  funext l
  fin_cases l <;> rfl
def First17Slot3 : Fin 29 → WideExact := ![(word 1587939157 0 0 0 0 0 0 0),(word 2120861929 0 0 0 0 0 0 0),(word 820106421 0 0 0 0 0 0 0),(word 344115852 0 0 0 0 0 0 0),(word 2058134219 0 0 0 0 0 0 0),(word 2045431275 0 0 0 0 0 0 0),(word 2094140032 0 0 0 0 0 0 0),(word 1535254783 0 0 0 0 0 0 0),(word 978129856 0 0 0 0 0 0 0),(word 270870160 0 0 0 0 0 0 0),(word 502060794 0 0 0 0 0 0 0),(word 1436636867 0 0 0 0 0 0 0),(word 688813085 0 0 0 0 0 0 0),(word 1507408204 0 0 0 0 0 0 0),(word 1112822964 0 0 0 0 0 0 0),(word 643878920 0 0 0 0 0 0 0),(word 33187267 0 0 0 0 0 0 0),(word 2134852982 0 0 0 0 0 0 0),(word 1789839197 0 0 0 0 0 0 0),(word 1192004663 0 0 0 0 0 0 0),(word 1841030544 0 0 0 0 0 0 0),(word 666626066 0 0 0 0 0 0 0),(word 131680061 0 0 0 0 0 0 0),(word 700354862 0 0 0 0 0 0 0),(word 1495118490 0 0 0 0 0 0 0),(word 2118933114 0 0 0 0 0 0 0),(word 1130213445 1333200925 1959453201 873677781 0 0 0 0),(word 507430708 769670277 1160040924 821456939 0 0 0 0),(word 610222741 1182364164 867337243 529212590 0 0 0 0)]
theorem First17Word3 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨58591,by omega⟩ : Fin 262144) 3)) = First17Slot3 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First17Packed0 First17Packed1 First17Decode0 First17Decode1 3]
  funext l
  fin_cases l <;> rfl
#print axioms First17Decode0
#print axioms First17Decode1
#print axioms First17Word0
#print axioms First17Word1
#print axioms First17Word2
#print axioms First17Word3
end AspisRefine.PinnedArithmetic
