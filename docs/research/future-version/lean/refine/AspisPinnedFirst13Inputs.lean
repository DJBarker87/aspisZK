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
def First13C1 : MixedLeafEncoding.C1 := ![(![912798387,1609202372,1079081972,810733230,1074586380,177952188,596618166,700999376,137658406,325081576,1428389325,1069284739,382588397,1751651482,2109647323,1410170466,1692821291,1299411634,735844747,1205525631,221722859,2050333742,1407939817,1752331554,1773544075,148231191],⟨⟨1743508587,487255716⟩,⟨1257033544,596899425⟩⟩),(![905177606,1635880475,546563623,1152710710,35816978,972301364,1079973924,616995589,1205492122,551661074,1078473526,601325324,1709584312,54345270,910344905,1435662574,216005189,1688833792,569670579,1362380724,1227628307,2024959598,1295208832,358211703,1191732144,1746123903],⟨⟨117549073,396073755⟩,⟨255456552,50951543⟩⟩),(![716896621,111054653,1366163403,69160112,669194655,848211777,1012475086,1750897583,1514164647,1304998545,2091695403,342360264,235093843,1597711642,685150272,1202323216,1778003393,1253823504,360584890,1489873292,1374808720,750802159,76332752,1895248992,1116901779,1694830144],⟨⟨985339812,91560348⟩,⟨1325728475,560590049⟩⟩),(![1904350124,470798486,1446673571,2049638469,778644940,631512194,262940711,1212859838,1913922409,532249159,256331673,10655009,622223851,812046009,942586112,1721026468,89447414,1247490878,1766791582,2068659628,1439314160,150765684,1176317563,989515670,1507767972,730216234],⟨⟨322554582,275948279⟩,⟨716749372,422031400⟩⟩)]
def First13C2 : MixedLeafEncoding.C2 := ![![⟨⟨1799247808,1920335936⟩,⟨793602073,1004863381⟩⟩,⟨⟨1853994964,615806204⟩,⟨1113341835,1404559592⟩⟩],![⟨⟨1302712426,1364074865⟩,⟨1468374842,990074385⟩⟩,⟨⟨601018303,842989318⟩,⟨1676370039,384343995⟩⟩],![⟨⟨792485221,1018849009⟩,⟨708243942,2105223550⟩⟩,⟨⟨865790568,398939727⟩,⟨1551860808,653327456⟩⟩],![⟨⟨835863278,377461726⟩,⟨406885387,1699810423⟩⟩,⟨⟨444960609,853578295⟩,⟨1657682486,142673013⟩⟩]]
theorem First13EncodeSlot0 : MixedLeafEncoding.encodeC1Slot (First13C1 0) = octets [179,50,104,54,196,122,234,95,244,123,81,64,174,206,82,48,12,227,12,64,188,85,155,10,182,171,143,35,208,102,200,41,38,128,52,8,232,89,96,19,205,125,35,85,131,253,187,63,237,213,205,22,154,20,104,104,219,169,190,125,98,126,13,84,43,103,230,100,178,114,115,77,139,25,220,43,127,220,218,71,235,56,55,13,46,156,53,122,233,116,235,83,34,117,114,104,139,34,182,105,23,212,213,8,107,212,235,103,164,238,10,29,72,207,236,74,97,246,147,35] := by rfl
theorem First13EncodeSlot1 : MixedLeafEncoding.encodeC1Slot (First13C1 1) = octets [6,234,243,53,27,142,129,97,39,230,147,32,54,248,180,68,18,134,34,2,52,36,244,57,36,24,95,64,5,155,198,36,154,89,218,71,18,174,225,32,54,51,72,64,12,127,215,35,184,47,230,101,54,62,61,3,201,194,66,54,238,120,146,85,69,250,223,12,0,143,169,100,179,123,244,33,180,71,52,81,19,31,44,73,110,110,178,120,128,81,51,77,119,224,89,21,176,99,8,71,127,188,19,104,17,168,1,7,27,155,155,23,40,245,57,15,119,117,9,3] := by rfl
theorem First13EncodeSlot2 : MixedLeafEncoding.encodeC1Slot (First13C1 2) = octets [109,249,186,42,61,143,158,6,203,255,109,81,176,76,31,4,159,25,227,39,65,175,142,50,206,36,89,60,175,147,92,104,167,81,64,90,145,178,200,77,43,189,172,124,200,0,104,20,83,63,3,14,26,37,59,95,64,144,214,40,16,255,169,71,193,45,250,105,16,212,187,74,186,22,126,21,140,169,205,88,144,234,241,81,239,84,192,44,208,190,140,4,96,52,247,112,147,145,146,66,64,14,5,101,164,23,187,58,156,25,117,5,219,2,5,79,225,236,105,33] := by rfl
theorem First13EncodeSlot3 : MixedLeafEncoding.encodeC1Slot (First13C1 3) = octets [172,19,130,113,150,208,15,28,163,124,58,86,69,0,43,122,204,45,105,46,130,28,164,37,39,40,172,15,190,197,74,72,105,35,20,114,71,122,185,31,153,79,71,15,33,149,162,0,235,97,22,37,185,214,102,48,0,185,46,56,164,199,148,102,246,219,84,5,62,51,91,74,158,25,79,105,172,61,77,123,240,48,202,85,116,128,252,8,123,46,29,70,150,207,250,58,164,182,222,89,42,55,134,43,214,202,57,19,247,162,114,16,60,186,184,42,40,176,39,25] := by rfl
theorem First13Selected0 : selectedPosition pinnedQueries 0 216710 = some 13 := by rfl
theorem First13Packed0 : packed pinnedParsed pinnedQueries 0 216710 = some (slice proofBytes 20871 480) := by
  exact packed_first_selected _ _ 0 216710 13 (by omega) First13Selected0
theorem First13Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 20871 480) = some First13C1 := by
  rw [leaf0_13Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  change MixedLeafEncoding.encodeC1Slot (First13C1 0) ++ (MixedLeafEncoding.encodeC1Slot (First13C1 1) ++ (MixedLeafEncoding.encodeC1Slot (First13C1 2) ++ (MixedLeafEncoding.encodeC1Slot (First13C1 3) ++ []))) = _
  rw [First13EncodeSlot0,First13EncodeSlot1,First13EncodeSlot2,First13EncodeSlot3]
  apply eq_from_slices 8 64 _ _ (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega) (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega)
  intro k hk
  interval_cases k
  all_goals simp only [slice,List.drop_append,List.take_append,take_octets,drop_octets,nil_octets,octets_length,List.length_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.drop_nil,List.take_succ_cons,List.take_zero,List.take_nil,List.nil_append,List.append_nil,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul] <;> rfl
theorem First13Selected1 : selectedPosition pinnedQueries 1 216710 = some 13 := by rfl
theorem First13Packed1 : packed pinnedParsed pinnedQueries 1 216710 = some (slice proofBytes 21351 128) := by
  exact packed_first_selected _ _ 1 216710 13 (by omega) First13Selected1
theorem First13Decode1 : MixedLeafDecoder.decodeC2 (slice proofBytes 21351 128) = some First13C2 := by
  rw [leaf1_13Payload]
  apply (MixedLeafDecoder.decodeC2_eq_some_iff _ _).mpr
  rfl
def First13Slot0 : Fin 29 → WideExact := ![(word 912798387 0 0 0 0 0 0 0),(word 1609202372 0 0 0 0 0 0 0),(word 1079081972 0 0 0 0 0 0 0),(word 810733230 0 0 0 0 0 0 0),(word 1074586380 0 0 0 0 0 0 0),(word 177952188 0 0 0 0 0 0 0),(word 596618166 0 0 0 0 0 0 0),(word 700999376 0 0 0 0 0 0 0),(word 137658406 0 0 0 0 0 0 0),(word 325081576 0 0 0 0 0 0 0),(word 1428389325 0 0 0 0 0 0 0),(word 1069284739 0 0 0 0 0 0 0),(word 382588397 0 0 0 0 0 0 0),(word 1751651482 0 0 0 0 0 0 0),(word 2109647323 0 0 0 0 0 0 0),(word 1410170466 0 0 0 0 0 0 0),(word 1692821291 0 0 0 0 0 0 0),(word 1299411634 0 0 0 0 0 0 0),(word 735844747 0 0 0 0 0 0 0),(word 1205525631 0 0 0 0 0 0 0),(word 221722859 0 0 0 0 0 0 0),(word 2050333742 0 0 0 0 0 0 0),(word 1407939817 0 0 0 0 0 0 0),(word 1752331554 0 0 0 0 0 0 0),(word 1773544075 0 0 0 0 0 0 0),(word 148231191 0 0 0 0 0 0 0),(word 1799247808 1920335936 793602073 1004863381 0 0 0 0),(word 1853994964 615806204 1113341835 1404559592 0 0 0 0),(word 1743508587 487255716 1257033544 596899425 0 0 0 0)]
theorem First13Word0 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨216710,by omega⟩ : Fin 262144) 0)) = First13Slot0 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First13Packed0 First13Packed1 First13Decode0 First13Decode1 0]
  funext l
  fin_cases l <;> rfl
def First13Slot1 : Fin 29 → WideExact := ![(word 905177606 0 0 0 0 0 0 0),(word 1635880475 0 0 0 0 0 0 0),(word 546563623 0 0 0 0 0 0 0),(word 1152710710 0 0 0 0 0 0 0),(word 35816978 0 0 0 0 0 0 0),(word 972301364 0 0 0 0 0 0 0),(word 1079973924 0 0 0 0 0 0 0),(word 616995589 0 0 0 0 0 0 0),(word 1205492122 0 0 0 0 0 0 0),(word 551661074 0 0 0 0 0 0 0),(word 1078473526 0 0 0 0 0 0 0),(word 601325324 0 0 0 0 0 0 0),(word 1709584312 0 0 0 0 0 0 0),(word 54345270 0 0 0 0 0 0 0),(word 910344905 0 0 0 0 0 0 0),(word 1435662574 0 0 0 0 0 0 0),(word 216005189 0 0 0 0 0 0 0),(word 1688833792 0 0 0 0 0 0 0),(word 569670579 0 0 0 0 0 0 0),(word 1362380724 0 0 0 0 0 0 0),(word 1227628307 0 0 0 0 0 0 0),(word 2024959598 0 0 0 0 0 0 0),(word 1295208832 0 0 0 0 0 0 0),(word 358211703 0 0 0 0 0 0 0),(word 1191732144 0 0 0 0 0 0 0),(word 1746123903 0 0 0 0 0 0 0),(word 1302712426 1364074865 1468374842 990074385 0 0 0 0),(word 601018303 842989318 1676370039 384343995 0 0 0 0),(word 117549073 396073755 255456552 50951543 0 0 0 0)]
theorem First13Word1 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨216710,by omega⟩ : Fin 262144) 1)) = First13Slot1 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First13Packed0 First13Packed1 First13Decode0 First13Decode1 1]
  funext l
  fin_cases l <;> rfl
def First13Slot2 : Fin 29 → WideExact := ![(word 716896621 0 0 0 0 0 0 0),(word 111054653 0 0 0 0 0 0 0),(word 1366163403 0 0 0 0 0 0 0),(word 69160112 0 0 0 0 0 0 0),(word 669194655 0 0 0 0 0 0 0),(word 848211777 0 0 0 0 0 0 0),(word 1012475086 0 0 0 0 0 0 0),(word 1750897583 0 0 0 0 0 0 0),(word 1514164647 0 0 0 0 0 0 0),(word 1304998545 0 0 0 0 0 0 0),(word 2091695403 0 0 0 0 0 0 0),(word 342360264 0 0 0 0 0 0 0),(word 235093843 0 0 0 0 0 0 0),(word 1597711642 0 0 0 0 0 0 0),(word 685150272 0 0 0 0 0 0 0),(word 1202323216 0 0 0 0 0 0 0),(word 1778003393 0 0 0 0 0 0 0),(word 1253823504 0 0 0 0 0 0 0),(word 360584890 0 0 0 0 0 0 0),(word 1489873292 0 0 0 0 0 0 0),(word 1374808720 0 0 0 0 0 0 0),(word 750802159 0 0 0 0 0 0 0),(word 76332752 0 0 0 0 0 0 0),(word 1895248992 0 0 0 0 0 0 0),(word 1116901779 0 0 0 0 0 0 0),(word 1694830144 0 0 0 0 0 0 0),(word 792485221 1018849009 708243942 2105223550 0 0 0 0),(word 865790568 398939727 1551860808 653327456 0 0 0 0),(word 985339812 91560348 1325728475 560590049 0 0 0 0)]
theorem First13Word2 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨216710,by omega⟩ : Fin 262144) 2)) = First13Slot2 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First13Packed0 First13Packed1 First13Decode0 First13Decode1 2]
  funext l
  fin_cases l <;> rfl
def First13Slot3 : Fin 29 → WideExact := ![(word 1904350124 0 0 0 0 0 0 0),(word 470798486 0 0 0 0 0 0 0),(word 1446673571 0 0 0 0 0 0 0),(word 2049638469 0 0 0 0 0 0 0),(word 778644940 0 0 0 0 0 0 0),(word 631512194 0 0 0 0 0 0 0),(word 262940711 0 0 0 0 0 0 0),(word 1212859838 0 0 0 0 0 0 0),(word 1913922409 0 0 0 0 0 0 0),(word 532249159 0 0 0 0 0 0 0),(word 256331673 0 0 0 0 0 0 0),(word 10655009 0 0 0 0 0 0 0),(word 622223851 0 0 0 0 0 0 0),(word 812046009 0 0 0 0 0 0 0),(word 942586112 0 0 0 0 0 0 0),(word 1721026468 0 0 0 0 0 0 0),(word 89447414 0 0 0 0 0 0 0),(word 1247490878 0 0 0 0 0 0 0),(word 1766791582 0 0 0 0 0 0 0),(word 2068659628 0 0 0 0 0 0 0),(word 1439314160 0 0 0 0 0 0 0),(word 150765684 0 0 0 0 0 0 0),(word 1176317563 0 0 0 0 0 0 0),(word 989515670 0 0 0 0 0 0 0),(word 1507767972 0 0 0 0 0 0 0),(word 730216234 0 0 0 0 0 0 0),(word 835863278 377461726 406885387 1699810423 0 0 0 0),(word 444960609 853578295 1657682486 142673013 0 0 0 0),(word 322554582 275948279 716749372 422031400 0 0 0 0)]
theorem First13Word3 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨216710,by omega⟩ : Fin 262144) 3)) = First13Slot3 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First13Packed0 First13Packed1 First13Decode0 First13Decode1 3]
  funext l
  fin_cases l <;> rfl
#print axioms First13Decode0
#print axioms First13Decode1
#print axioms First13Word0
#print axioms First13Word1
#print axioms First13Word2
#print axioms First13Word3
end AspisRefine.PinnedArithmetic
