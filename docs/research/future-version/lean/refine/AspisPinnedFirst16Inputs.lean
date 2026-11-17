import AspisPinnedTree0LeafGroup05
import AspisPinnedTree1LeafGroup05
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
def First16C1 : MixedLeafEncoding.C1 := ![(![383646462,1168174994,1668452565,1725054993,2046006200,1623990662,262884025,676660111,1253847952,1425566910,114550044,1046957768,1762908735,2074066396,963650250,1541543135,683855903,945380166,1737713353,1023317041,1776478445,1465183491,1438300743,64357049,460690267,1613164282],⟨⟨581464941,376100025⟩,⟨353126462,719367340⟩⟩),(![114521907,339621500,665934068,682425963,2010248770,932463725,159312846,1988556544,1884621250,1581395875,1624452120,686750474,649219724,1266045690,1741965474,816943314,1514797590,1787905401,513468455,1629977144,861848941,1985146147,2125522646,1791951784,680833510,1606055999],⟨⟨1185677518,819888186⟩,⟨1432573365,1317884008⟩⟩),(![472285940,1537703861,1992179409,322774721,213316902,1994084423,479973677,526929710,1602910000,1197637229,952108723,1814436769,1741983844,814939726,609549887,577616677,905026100,188677378,1103429855,1377506226,908293994,1992899825,915376960,1589577777,713438066,1384337263],⟨⟨1657463822,179712540⟩,⟨865699671,357597602⟩⟩),(![1161393733,252626101,1149052738,147031578,1385969116,1038308172,542653238,121410343,376304148,1367313830,519956703,172597396,10664785,2046652557,1669614477,1815046028,653532809,1563388791,687325791,1118525752,939798099,1210279762,1408400557,1823432132,965303985,1981927127],⟨⟨996107283,974348495⟩,⟨2059760624,639500223⟩⟩)]
def First16C2 : MixedLeafEncoding.C2 := ![![⟨⟨540538034,1544160479⟩,⟨1674795230,1406776296⟩⟩,⟨⟨1613060480,484390464⟩,⟨741020355,1915363978⟩⟩],![⟨⟨21778968,1916323189⟩,⟨838583092,159104161⟩⟩,⟨⟨240797992,154139966⟩,⟨183598075,1155673902⟩⟩],![⟨⟨863330529,345096576⟩,⟨2030038985,146720402⟩⟩,⟨⟨1209487073,1304644965⟩,⟨2051100404,1100068505⟩⟩],![⟨⟨884992656,735836609⟩,⟨943728608,2086793370⟩⟩,⟨⟨585884150,1287364193⟩,⟨1545949233,1689036705⟩⟩]]
theorem First16EncodeSlot0 : MixedLeafEncoding.encodeC1Slot (First16C1 0) = octets [254,250,221,22,146,239,160,69,213,144,114,99,17,64,210,102,184,147,243,121,134,33,204,96,185,74,171,15,143,3,85,40,144,51,188,74,190,108,248,84,28,229,211,6,200,78,103,62,63,218,19,105,220,189,159,123,202,34,112,57,223,20,226,91,31,208,194,40,70,91,89,56,201,102,147,103,49,148,254,60,237,232,226,105,3,237,84,87,71,186,186,85,185,2,214,3,91,147,117,27,250,238,38,96,109,115,168,34,185,212,106,22,62,72,12,21,172,172,224,42] := by rfl
theorem First16EncodeSlot1 : MixedLeafEncoding.encodeC1Slot (First16C1 1) = octets [51,119,211,6,124,54,62,20,244,88,177,39,107,254,172,40,66,246,209,119,109,68,148,55,206,235,126,9,0,247,134,118,194,9,85,112,163,47,66,94,24,44,211,96,10,251,238,40,140,78,178,38,250,82,118,75,162,72,212,103,210,144,177,48,22,250,73,90,121,69,145,106,39,232,154,30,56,122,39,97,109,197,94,51,35,237,82,118,214,230,176,126,168,3,207,106,230,177,148,40,63,120,186,95,206,0,172,70,58,128,222,48,181,85,99,85,104,80,141,78] := by rfl
theorem First16EncodeSlot2 : MixedLeafEncoding.encodeC1Slot (First16C1 2) = octets [244,130,38,28,181,127,167,91,209,62,190,118,193,38,61,19,38,245,182,12,71,80,219,118,45,209,155,28,46,79,104,31,48,119,138,95,109,126,98,71,179,6,192,56,161,27,38,108,100,144,212,103,78,254,146,48,63,254,84,36,37,187,109,34,52,154,241,53,2,253,62,11,223,0,197,65,178,19,27,82,106,119,35,54,241,60,201,118,64,139,143,54,49,8,191,94,114,51,134,42,111,79,131,82,14,228,202,98,28,50,182,10,87,135,153,51,162,129,80,21] := by rfl
theorem First16EncodeSlot3 : MixedLeafEncoding.encodeC1Slot (First16C1 3) = octets [69,118,57,69,181,196,14,15,66,39,125,68,26,134,195,8,220,53,156,82,76,83,227,61,54,59,88,32,39,147,60,7,20,242,109,22,166,141,127,81,223,232,253,30,148,160,73,10,81,187,162,0,141,112,253,121,141,75,132,99,140,103,47,108,137,30,244,38,119,107,47,93,95,194,247,40,56,89,171,66,83,46,4,56,82,103,35,72,173,124,242,83,196,93,175,108,177,94,137,57,215,206,33,118,19,100,95,59,207,96,19,58,240,115,197,122,191,255,29,38] := by rfl
theorem First16Selected0 : selectedPosition pinnedQueries 0 252307 = some 16 := by rfl
theorem First16Packed0 : packed pinnedParsed pinnedQueries 0 252307 = some (slice proofBytes 23367 480) := by
  exact packed_first_selected _ _ 0 252307 16 (by omega) First16Selected0
theorem First16Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 23367 480) = some First16C1 := by
  rw [leaf0_16Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  change MixedLeafEncoding.encodeC1Slot (First16C1 0) ++ (MixedLeafEncoding.encodeC1Slot (First16C1 1) ++ (MixedLeafEncoding.encodeC1Slot (First16C1 2) ++ (MixedLeafEncoding.encodeC1Slot (First16C1 3) ++ []))) = _
  rw [First16EncodeSlot0,First16EncodeSlot1,First16EncodeSlot2,First16EncodeSlot3]
  apply eq_from_slices 8 64 _ _ (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega) (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega)
  intro k hk
  interval_cases k
  all_goals simp only [slice,List.drop_append,List.take_append,take_octets,drop_octets,nil_octets,octets_length,List.length_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.drop_nil,List.take_succ_cons,List.take_zero,List.take_nil,List.nil_append,List.append_nil,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul] <;> rfl
theorem First16Selected1 : selectedPosition pinnedQueries 1 252307 = some 16 := by rfl
theorem First16Packed1 : packed pinnedParsed pinnedQueries 1 252307 = some (slice proofBytes 23847 128) := by
  exact packed_first_selected _ _ 1 252307 16 (by omega) First16Selected1
theorem First16Decode1 : MixedLeafDecoder.decodeC2 (slice proofBytes 23847 128) = some First16C2 := by
  rw [leaf1_16Payload]
  apply (MixedLeafDecoder.decodeC2_eq_some_iff _ _).mpr
  rfl
def First16Slot0 : Fin 29 → WideExact := ![(word 383646462 0 0 0 0 0 0 0),(word 1168174994 0 0 0 0 0 0 0),(word 1668452565 0 0 0 0 0 0 0),(word 1725054993 0 0 0 0 0 0 0),(word 2046006200 0 0 0 0 0 0 0),(word 1623990662 0 0 0 0 0 0 0),(word 262884025 0 0 0 0 0 0 0),(word 676660111 0 0 0 0 0 0 0),(word 1253847952 0 0 0 0 0 0 0),(word 1425566910 0 0 0 0 0 0 0),(word 114550044 0 0 0 0 0 0 0),(word 1046957768 0 0 0 0 0 0 0),(word 1762908735 0 0 0 0 0 0 0),(word 2074066396 0 0 0 0 0 0 0),(word 963650250 0 0 0 0 0 0 0),(word 1541543135 0 0 0 0 0 0 0),(word 683855903 0 0 0 0 0 0 0),(word 945380166 0 0 0 0 0 0 0),(word 1737713353 0 0 0 0 0 0 0),(word 1023317041 0 0 0 0 0 0 0),(word 1776478445 0 0 0 0 0 0 0),(word 1465183491 0 0 0 0 0 0 0),(word 1438300743 0 0 0 0 0 0 0),(word 64357049 0 0 0 0 0 0 0),(word 460690267 0 0 0 0 0 0 0),(word 1613164282 0 0 0 0 0 0 0),(word 540538034 1544160479 1674795230 1406776296 0 0 0 0),(word 1613060480 484390464 741020355 1915363978 0 0 0 0),(word 581464941 376100025 353126462 719367340 0 0 0 0)]
theorem First16Word0 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨252307,by omega⟩ : Fin 262144) 0)) = First16Slot0 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First16Packed0 First16Packed1 First16Decode0 First16Decode1 0]
  funext l
  fin_cases l <;> rfl
def First16Slot1 : Fin 29 → WideExact := ![(word 114521907 0 0 0 0 0 0 0),(word 339621500 0 0 0 0 0 0 0),(word 665934068 0 0 0 0 0 0 0),(word 682425963 0 0 0 0 0 0 0),(word 2010248770 0 0 0 0 0 0 0),(word 932463725 0 0 0 0 0 0 0),(word 159312846 0 0 0 0 0 0 0),(word 1988556544 0 0 0 0 0 0 0),(word 1884621250 0 0 0 0 0 0 0),(word 1581395875 0 0 0 0 0 0 0),(word 1624452120 0 0 0 0 0 0 0),(word 686750474 0 0 0 0 0 0 0),(word 649219724 0 0 0 0 0 0 0),(word 1266045690 0 0 0 0 0 0 0),(word 1741965474 0 0 0 0 0 0 0),(word 816943314 0 0 0 0 0 0 0),(word 1514797590 0 0 0 0 0 0 0),(word 1787905401 0 0 0 0 0 0 0),(word 513468455 0 0 0 0 0 0 0),(word 1629977144 0 0 0 0 0 0 0),(word 861848941 0 0 0 0 0 0 0),(word 1985146147 0 0 0 0 0 0 0),(word 2125522646 0 0 0 0 0 0 0),(word 1791951784 0 0 0 0 0 0 0),(word 680833510 0 0 0 0 0 0 0),(word 1606055999 0 0 0 0 0 0 0),(word 21778968 1916323189 838583092 159104161 0 0 0 0),(word 240797992 154139966 183598075 1155673902 0 0 0 0),(word 1185677518 819888186 1432573365 1317884008 0 0 0 0)]
theorem First16Word1 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨252307,by omega⟩ : Fin 262144) 1)) = First16Slot1 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First16Packed0 First16Packed1 First16Decode0 First16Decode1 1]
  funext l
  fin_cases l <;> rfl
def First16Slot2 : Fin 29 → WideExact := ![(word 472285940 0 0 0 0 0 0 0),(word 1537703861 0 0 0 0 0 0 0),(word 1992179409 0 0 0 0 0 0 0),(word 322774721 0 0 0 0 0 0 0),(word 213316902 0 0 0 0 0 0 0),(word 1994084423 0 0 0 0 0 0 0),(word 479973677 0 0 0 0 0 0 0),(word 526929710 0 0 0 0 0 0 0),(word 1602910000 0 0 0 0 0 0 0),(word 1197637229 0 0 0 0 0 0 0),(word 952108723 0 0 0 0 0 0 0),(word 1814436769 0 0 0 0 0 0 0),(word 1741983844 0 0 0 0 0 0 0),(word 814939726 0 0 0 0 0 0 0),(word 609549887 0 0 0 0 0 0 0),(word 577616677 0 0 0 0 0 0 0),(word 905026100 0 0 0 0 0 0 0),(word 188677378 0 0 0 0 0 0 0),(word 1103429855 0 0 0 0 0 0 0),(word 1377506226 0 0 0 0 0 0 0),(word 908293994 0 0 0 0 0 0 0),(word 1992899825 0 0 0 0 0 0 0),(word 915376960 0 0 0 0 0 0 0),(word 1589577777 0 0 0 0 0 0 0),(word 713438066 0 0 0 0 0 0 0),(word 1384337263 0 0 0 0 0 0 0),(word 863330529 345096576 2030038985 146720402 0 0 0 0),(word 1209487073 1304644965 2051100404 1100068505 0 0 0 0),(word 1657463822 179712540 865699671 357597602 0 0 0 0)]
theorem First16Word2 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨252307,by omega⟩ : Fin 262144) 2)) = First16Slot2 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First16Packed0 First16Packed1 First16Decode0 First16Decode1 2]
  funext l
  fin_cases l <;> rfl
def First16Slot3 : Fin 29 → WideExact := ![(word 1161393733 0 0 0 0 0 0 0),(word 252626101 0 0 0 0 0 0 0),(word 1149052738 0 0 0 0 0 0 0),(word 147031578 0 0 0 0 0 0 0),(word 1385969116 0 0 0 0 0 0 0),(word 1038308172 0 0 0 0 0 0 0),(word 542653238 0 0 0 0 0 0 0),(word 121410343 0 0 0 0 0 0 0),(word 376304148 0 0 0 0 0 0 0),(word 1367313830 0 0 0 0 0 0 0),(word 519956703 0 0 0 0 0 0 0),(word 172597396 0 0 0 0 0 0 0),(word 10664785 0 0 0 0 0 0 0),(word 2046652557 0 0 0 0 0 0 0),(word 1669614477 0 0 0 0 0 0 0),(word 1815046028 0 0 0 0 0 0 0),(word 653532809 0 0 0 0 0 0 0),(word 1563388791 0 0 0 0 0 0 0),(word 687325791 0 0 0 0 0 0 0),(word 1118525752 0 0 0 0 0 0 0),(word 939798099 0 0 0 0 0 0 0),(word 1210279762 0 0 0 0 0 0 0),(word 1408400557 0 0 0 0 0 0 0),(word 1823432132 0 0 0 0 0 0 0),(word 965303985 0 0 0 0 0 0 0),(word 1981927127 0 0 0 0 0 0 0),(word 884992656 735836609 943728608 2086793370 0 0 0 0),(word 585884150 1287364193 1545949233 1689036705 0 0 0 0),(word 996107283 974348495 2059760624 639500223 0 0 0 0)]
theorem First16Word3 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨252307,by omega⟩ : Fin 262144) 3)) = First16Slot3 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First16Packed0 First16Packed1 First16Decode0 First16Decode1 3]
  funext l
  fin_cases l <;> rfl
#print axioms First16Decode0
#print axioms First16Decode1
#print axioms First16Word0
#print axioms First16Word1
#print axioms First16Word2
#print axioms First16Word3
end AspisRefine.PinnedArithmetic
