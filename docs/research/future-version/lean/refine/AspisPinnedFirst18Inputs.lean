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
def First18C1 : MixedLeafEncoding.C1 := ![(![1582503706,230863887,255301997,854341288,132681821,2022441889,1387655740,970870128,1518786401,1458553612,283499657,111769443,528473837,921411137,1791991090,1475644652,39317791,1004787094,1012797779,1553174336,12658529,711162883,1772518356,478130882,1289152905,562136829],⟨⟨2010326521,111223004⟩,⟨1078555477,407648312⟩⟩),(![1090270613,543998030,1089352998,1287178695,40814182,1477883852,1318007977,1180214836,1540086962,882056534,1465618949,433707007,1763200099,1969117960,325675565,208824560,2027429195,105783736,1487984220,1013800227,1583684857,1491532939,1334445804,2094428679,901976546,1671177287],⟨⟨1034542385,564792707⟩,⟨969326575,971294031⟩⟩),(![249543450,382610683,1243157787,169753730,2075847576,1702535515,5443152,1051421454,2026172819,2092005647,1573948331,87708430,693426984,1385615455,175749214,2054301619,1052537811,1823219905,1967351626,71358221,835446901,65349923,1365969220,454853289,178657211,1656157334],⟨⟨1055232645,1436600891⟩,⟨1304137101,150510384⟩⟩),(![418397301,1031811167,1111908831,511155426,867161462,2091789540,2031879273,473397980,282080473,1729042163,2007365624,1060922305,1689050832,1028595311,1918658507,833705350,1880926914,177611655,836453266,1381023048,2041409985,1722349680,1071279654,466663410,2037137830,1022625497],⟨⟨1444561054,145229240⟩,⟨1422002428,357055701⟩⟩)]
def First18C2 : MixedLeafEncoding.C2 := ![![⟨⟨520213756,1612723490⟩,⟨1431473500,773949076⟩⟩,⟨⟨1412395122,1050403972⟩,⟨1746823744,1472949830⟩⟩],![⟨⟨1068385246,1871874651⟩,⟨1397125877,429548339⟩⟩,⟨⟨1762636648,1350840225⟩,⟨23041542,489250912⟩⟩],![⟨⟨1677806772,639953662⟩,⟨578235031,1390029197⟩⟩,⟨⟨1192333443,967562661⟩,⟨114337539,262059948⟩⟩],![⟨⟨1343364578,1435982024⟩,⟨1453104460,1095340024⟩⟩,⟨⟨1625066454,1568521110⟩,⟨826501777,1067782761⟩⟩]]
theorem First18EncodeSlot0 : MixedLeafEncoding.encodeC1Slot (First18C1 0) = octets [26,23,83,94,15,180,194,13,109,153,55,15,168,54,236,50,93,144,232,7,161,3,140,120,60,242,181,82,112,77,222,57,97,215,134,90,12,195,239,86,137,220,229,16,99,119,169,6,237,222,127,31,65,158,235,54,50,157,207,106,236,140,244,87,31,241,87,2,150,213,227,59,83,17,94,60,64,143,147,92,97,39,193,0,3,124,99,42,212,123,166,105,194,178,127,28,137,233,214,76,253,134,129,33,249,37,211,119,220,32,161,6,85,115,73,64,56,56,76,24] := by rfl
theorem First18EncodeSlot1 : MixedLeafEncoding.encodeC1Slot (First18C1 1) = octets [149,53,252,64,78,192,108,32,38,53,238,64,199,201,184,76,102,198,110,2,204,183,22,88,169,52,143,78,52,166,88,70,178,220,203,91,86,29,147,52,5,146,91,87,255,215,217,25,99,76,24,105,8,91,94,117,45,106,105,19,240,104,114,12,75,29,216,120,184,33,78,6,92,214,176,88,35,93,109,60,249,28,101,94,139,252,230,88,236,6,138,79,7,114,214,124,226,17,195,53,71,36,156,99,49,221,169,61,131,13,170,33,239,191,198,57,79,197,228,57] := by rfl
theorem First18EncodeSlot2 : MixedLeafEncoding.encodeC1Slot (First18C1 2) = octets [26,187,223,14,251,44,206,22,27,21,25,74,130,60,30,10,152,235,186,123,91,161,122,101,80,14,83,0,14,107,171,62,147,241,196,120,15,121,177,124,171,139,208,93,14,83,58,5,40,219,84,41,95,208,150,82,94,184,121,10,179,39,114,122,211,115,188,62,193,32,172,108,74,103,67,117,13,215,64,4,117,232,203,49,35,41,229,3,68,9,107,81,169,130,28,27,187,23,166,10,150,244,182,98,133,146,229,62,59,202,160,85,141,141,187,77,48,155,248,8] := by rfl
theorem First18EncodeSlot3 : MixedLeafEncoding.encodeC1Slot (First18C1 3) = octets [117,60,240,24,95,48,128,61,223,97,70,66,226,156,119,30,118,213,175,51,228,44,174,124,105,4,28,121,220,122,55,28,217,52,208,16,243,22,15,103,248,247,165,119,193,99,60,63,208,222,172,100,111,30,79,61,203,103,92,114,134,85,177,49,194,170,28,112,135,35,150,10,146,67,219,49,72,189,80,82,193,113,173,121,112,248,168,102,38,110,218,63,242,183,208,27,166,65,108,121,217,6,244,60,158,64,26,86,184,5,168,8,252,8,194,84,213,60,72,21] := by rfl
theorem First18Selected0 : selectedPosition pinnedQueries 0 121402 = some 18 := by rfl
theorem First18Packed0 : packed pinnedParsed pinnedQueries 0 121402 = some (slice proofBytes 25031 480) := by
  exact packed_first_selected _ _ 0 121402 18 (by omega) First18Selected0
theorem First18Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 25031 480) = some First18C1 := by
  rw [leaf0_18Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  change MixedLeafEncoding.encodeC1Slot (First18C1 0) ++ (MixedLeafEncoding.encodeC1Slot (First18C1 1) ++ (MixedLeafEncoding.encodeC1Slot (First18C1 2) ++ (MixedLeafEncoding.encodeC1Slot (First18C1 3) ++ []))) = _
  rw [First18EncodeSlot0,First18EncodeSlot1,First18EncodeSlot2,First18EncodeSlot3]
  apply eq_from_slices 8 64 _ _ (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega) (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega)
  intro k hk
  interval_cases k
  all_goals simp only [slice,List.drop_append,List.take_append,take_octets,drop_octets,nil_octets,octets_length,List.length_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.drop_nil,List.take_succ_cons,List.take_zero,List.take_nil,List.nil_append,List.append_nil,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul] <;> rfl
theorem First18Selected1 : selectedPosition pinnedQueries 1 121402 = some 18 := by rfl
theorem First18Packed1 : packed pinnedParsed pinnedQueries 1 121402 = some (slice proofBytes 25511 128) := by
  exact packed_first_selected _ _ 1 121402 18 (by omega) First18Selected1
theorem First18Decode1 : MixedLeafDecoder.decodeC2 (slice proofBytes 25511 128) = some First18C2 := by
  rw [leaf1_18Payload]
  apply (MixedLeafDecoder.decodeC2_eq_some_iff _ _).mpr
  rfl
def First18Slot0 : Fin 29 → WideExact := ![(word 1582503706 0 0 0 0 0 0 0),(word 230863887 0 0 0 0 0 0 0),(word 255301997 0 0 0 0 0 0 0),(word 854341288 0 0 0 0 0 0 0),(word 132681821 0 0 0 0 0 0 0),(word 2022441889 0 0 0 0 0 0 0),(word 1387655740 0 0 0 0 0 0 0),(word 970870128 0 0 0 0 0 0 0),(word 1518786401 0 0 0 0 0 0 0),(word 1458553612 0 0 0 0 0 0 0),(word 283499657 0 0 0 0 0 0 0),(word 111769443 0 0 0 0 0 0 0),(word 528473837 0 0 0 0 0 0 0),(word 921411137 0 0 0 0 0 0 0),(word 1791991090 0 0 0 0 0 0 0),(word 1475644652 0 0 0 0 0 0 0),(word 39317791 0 0 0 0 0 0 0),(word 1004787094 0 0 0 0 0 0 0),(word 1012797779 0 0 0 0 0 0 0),(word 1553174336 0 0 0 0 0 0 0),(word 12658529 0 0 0 0 0 0 0),(word 711162883 0 0 0 0 0 0 0),(word 1772518356 0 0 0 0 0 0 0),(word 478130882 0 0 0 0 0 0 0),(word 1289152905 0 0 0 0 0 0 0),(word 562136829 0 0 0 0 0 0 0),(word 520213756 1612723490 1431473500 773949076 0 0 0 0),(word 1412395122 1050403972 1746823744 1472949830 0 0 0 0),(word 2010326521 111223004 1078555477 407648312 0 0 0 0)]
theorem First18Word0 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨121402,by omega⟩ : Fin 262144) 0)) = First18Slot0 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First18Packed0 First18Packed1 First18Decode0 First18Decode1 0]
  funext l
  fin_cases l <;> rfl
def First18Slot1 : Fin 29 → WideExact := ![(word 1090270613 0 0 0 0 0 0 0),(word 543998030 0 0 0 0 0 0 0),(word 1089352998 0 0 0 0 0 0 0),(word 1287178695 0 0 0 0 0 0 0),(word 40814182 0 0 0 0 0 0 0),(word 1477883852 0 0 0 0 0 0 0),(word 1318007977 0 0 0 0 0 0 0),(word 1180214836 0 0 0 0 0 0 0),(word 1540086962 0 0 0 0 0 0 0),(word 882056534 0 0 0 0 0 0 0),(word 1465618949 0 0 0 0 0 0 0),(word 433707007 0 0 0 0 0 0 0),(word 1763200099 0 0 0 0 0 0 0),(word 1969117960 0 0 0 0 0 0 0),(word 325675565 0 0 0 0 0 0 0),(word 208824560 0 0 0 0 0 0 0),(word 2027429195 0 0 0 0 0 0 0),(word 105783736 0 0 0 0 0 0 0),(word 1487984220 0 0 0 0 0 0 0),(word 1013800227 0 0 0 0 0 0 0),(word 1583684857 0 0 0 0 0 0 0),(word 1491532939 0 0 0 0 0 0 0),(word 1334445804 0 0 0 0 0 0 0),(word 2094428679 0 0 0 0 0 0 0),(word 901976546 0 0 0 0 0 0 0),(word 1671177287 0 0 0 0 0 0 0),(word 1068385246 1871874651 1397125877 429548339 0 0 0 0),(word 1762636648 1350840225 23041542 489250912 0 0 0 0),(word 1034542385 564792707 969326575 971294031 0 0 0 0)]
theorem First18Word1 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨121402,by omega⟩ : Fin 262144) 1)) = First18Slot1 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First18Packed0 First18Packed1 First18Decode0 First18Decode1 1]
  funext l
  fin_cases l <;> rfl
def First18Slot2 : Fin 29 → WideExact := ![(word 249543450 0 0 0 0 0 0 0),(word 382610683 0 0 0 0 0 0 0),(word 1243157787 0 0 0 0 0 0 0),(word 169753730 0 0 0 0 0 0 0),(word 2075847576 0 0 0 0 0 0 0),(word 1702535515 0 0 0 0 0 0 0),(word 5443152 0 0 0 0 0 0 0),(word 1051421454 0 0 0 0 0 0 0),(word 2026172819 0 0 0 0 0 0 0),(word 2092005647 0 0 0 0 0 0 0),(word 1573948331 0 0 0 0 0 0 0),(word 87708430 0 0 0 0 0 0 0),(word 693426984 0 0 0 0 0 0 0),(word 1385615455 0 0 0 0 0 0 0),(word 175749214 0 0 0 0 0 0 0),(word 2054301619 0 0 0 0 0 0 0),(word 1052537811 0 0 0 0 0 0 0),(word 1823219905 0 0 0 0 0 0 0),(word 1967351626 0 0 0 0 0 0 0),(word 71358221 0 0 0 0 0 0 0),(word 835446901 0 0 0 0 0 0 0),(word 65349923 0 0 0 0 0 0 0),(word 1365969220 0 0 0 0 0 0 0),(word 454853289 0 0 0 0 0 0 0),(word 178657211 0 0 0 0 0 0 0),(word 1656157334 0 0 0 0 0 0 0),(word 1677806772 639953662 578235031 1390029197 0 0 0 0),(word 1192333443 967562661 114337539 262059948 0 0 0 0),(word 1055232645 1436600891 1304137101 150510384 0 0 0 0)]
theorem First18Word2 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨121402,by omega⟩ : Fin 262144) 2)) = First18Slot2 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First18Packed0 First18Packed1 First18Decode0 First18Decode1 2]
  funext l
  fin_cases l <;> rfl
def First18Slot3 : Fin 29 → WideExact := ![(word 418397301 0 0 0 0 0 0 0),(word 1031811167 0 0 0 0 0 0 0),(word 1111908831 0 0 0 0 0 0 0),(word 511155426 0 0 0 0 0 0 0),(word 867161462 0 0 0 0 0 0 0),(word 2091789540 0 0 0 0 0 0 0),(word 2031879273 0 0 0 0 0 0 0),(word 473397980 0 0 0 0 0 0 0),(word 282080473 0 0 0 0 0 0 0),(word 1729042163 0 0 0 0 0 0 0),(word 2007365624 0 0 0 0 0 0 0),(word 1060922305 0 0 0 0 0 0 0),(word 1689050832 0 0 0 0 0 0 0),(word 1028595311 0 0 0 0 0 0 0),(word 1918658507 0 0 0 0 0 0 0),(word 833705350 0 0 0 0 0 0 0),(word 1880926914 0 0 0 0 0 0 0),(word 177611655 0 0 0 0 0 0 0),(word 836453266 0 0 0 0 0 0 0),(word 1381023048 0 0 0 0 0 0 0),(word 2041409985 0 0 0 0 0 0 0),(word 1722349680 0 0 0 0 0 0 0),(word 1071279654 0 0 0 0 0 0 0),(word 466663410 0 0 0 0 0 0 0),(word 2037137830 0 0 0 0 0 0 0),(word 1022625497 0 0 0 0 0 0 0),(word 1343364578 1435982024 1453104460 1095340024 0 0 0 0),(word 1625066454 1568521110 826501777 1067782761 0 0 0 0),(word 1444561054 145229240 1422002428 357055701 0 0 0 0)]
theorem First18Word3 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨121402,by omega⟩ : Fin 262144) 3)) = First18Slot3 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First18Packed0 First18Packed1 First18Decode0 First18Decode1 3]
  funext l
  fin_cases l <;> rfl
#print axioms First18Decode0
#print axioms First18Decode1
#print axioms First18Word0
#print axioms First18Word1
#print axioms First18Word2
#print axioms First18Word3
end AspisRefine.PinnedArithmetic
