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
def First00C1 : MixedLeafEncoding.C1 := ![(![1394404348,371826749,1015855832,256684996,1311116385,425844574,957303834,1532255589,447760132,1290167810,793344289,139466608,1562590686,260345198,419765019,1762374893,380619623,851758858,1518336140,1270769767,447108279,1318660700,680090812,764079352,2073562048,2091193231],⟨⟨409022457,1304670245⟩,⟨1326931185,462621732⟩⟩),(![1071530157,759442301,399406180,390655451,1173008406,590570171,1536589745,1270976281,64159246,1505883638,306869981,281252566,651230387,1592420952,1541186249,1225512326,929455875,637499917,997771140,1487008320,1853472516,855249868,642759746,843670006,2053012260,981259814],⟨⟨516960859,1400415265⟩,⟨1780496250,1586822822⟩⟩),(![1069200610,1313740949,1667217854,1328526297,1632387178,495265836,1005200449,542693320,33990244,497010728,1493539531,1270770109,772220308,1660004669,370902014,1202554491,1038196666,893886765,994259979,1034655373,1155834426,109736769,1874661514,1082438912,2028822132,9487069],⟨⟨1865633615,945347994⟩,⟨1517871896,327029392⟩⟩),(![1963386660,1857957514,192601545,228380814,188221943,1663370759,976997208,1372686187,574823810,644959857,1374579655,534665877,1926861377,712314397,590833426,531495543,1042300038,1317171271,648523913,89571326,769756088,1825193269,332015810,1385033401,832865872,1327365540],⟨⟨576964923,211378692⟩,⟨1891985713,499983532⟩⟩)]
def First00C2 : MixedLeafEncoding.C2 := ![![⟨⟨1882554993,1771558810⟩,⟨907145534,269773124⟩⟩,⟨⟨1918173085,2068984933⟩,⟨2794920,324458405⟩⟩],![⟨⟨926961603,1830739901⟩,⟨636834609,117369970⟩⟩,⟨⟨1248104187,290495046⟩,⟨100936191,370867146⟩⟩],![⟨⟨325305344,2024518767⟩,⟨710427312,243100611⟩⟩,⟨⟨1120806679,1105945918⟩,⟨1377623905,1039550567⟩⟩],![⟨⟨1829672158,1397702409⟩,⟨584259540,1785136530⟩⟩,⟨⟨540569912,915596853⟩,⟨20787070,343716728⟩⟩]]
theorem First00EncodeSlot0 : MixedLeafEncoding.encodeC1Slot (First00C1 0) = octets [252,235,28,83,61,160,41,22,216,186,140,60,196,179,76,15,97,12,38,78,94,223,97,25,26,76,15,57,101,93,84,91,4,71,176,26,2,102,230,76,33,121,73,47,112,23,80,8,222,61,35,93,110,141,132,15,27,27,5,25,237,180,11,105,103,203,175,22,10,207,196,50,140,248,127,90,103,104,190,75,183,84,166,26,92,42,153,78,188,92,137,40,248,236,138,45,192,11,152,123,143,19,165,124,249,47,97,24,37,176,195,77,241,92,23,79,36,12,147,27] := by rfl
theorem First00EncodeSlot1 : MixedLeafEncoding.encodeC1Slot (First00C1 1) = octets [173,64,222,63,125,43,68,45,100,116,206,23,219,237,72,23,22,176,234,69,187,98,51,35,177,127,150,91,25,143,193,75,14,254,210,3,246,245,193,89,221,118,74,18,214,146,195,16,179,252,208,38,88,106,234,94,201,162,220,91,134,213,11,73,3,95,102,55,13,122,255,37,132,199,120,59,64,242,161,88,4,191,121,110,204,19,250,50,66,188,79,38,246,97,73,50,36,123,94,122,38,214,124,58,91,50,208,30,33,164,120,83,122,55,32,106,166,254,148,94] := by rfl
theorem First00EncodeSlot2 : MixedLeafEncoding.encodeC1Slot (First00C1 2) = octets [226,180,186,63,149,24,78,78,190,185,95,99,217,179,47,79,106,64,76,97,44,40,133,29,65,36,234,59,200,215,88,32,100,166,6,2,40,200,159,29,203,154,5,89,189,105,190,75,148,37,7,46,61,169,241,98,254,131,27,22,123,134,173,71,186,159,225,61,45,161,71,53,11,52,67,59,141,150,171,61,58,162,228,68,65,115,138,6,138,16,189,111,0,181,132,64,116,94,237,120,221,194,144,0,79,79,51,111,154,221,88,56,24,227,120,90,144,18,126,19] := by rfl
theorem First00EncodeSlot3 : MixedLeafEncoding.encodeC1Slot (First00C1 3) = octets [36,231,6,117,138,46,190,110,201,221,122,11,142,208,156,13,247,9,56,11,7,6,37,99,88,203,59,58,107,135,209,81,130,29,67,34,113,78,113,38,199,107,238,81,149,90,222,31,65,146,217,114,29,14,117,42,18,103,55,35,119,250,173,31,134,60,32,62,71,112,130,78,137,176,167,38,254,191,86,5,184,139,225,45,53,61,202,108,194,40,202,19,185,238,141,82,80,134,164,49,164,253,29,79,59,201,99,34,4,98,153,12,49,105,197,112,172,36,205,29] := by rfl
theorem First00Selected0 : selectedPosition pinnedQueries 0 44215 = some 0 := by rfl
theorem First00Packed0 : packed pinnedParsed pinnedQueries 0 44215 = some (slice proofBytes 10055 480) := by
  exact packed_first_selected _ _ 0 44215 0 (by omega) First00Selected0
theorem First00Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 10055 480) = some First00C1 := by
  rw [leaf0_0Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  change MixedLeafEncoding.encodeC1Slot (First00C1 0) ++ (MixedLeafEncoding.encodeC1Slot (First00C1 1) ++ (MixedLeafEncoding.encodeC1Slot (First00C1 2) ++ (MixedLeafEncoding.encodeC1Slot (First00C1 3) ++ []))) = _
  rw [First00EncodeSlot0,First00EncodeSlot1,First00EncodeSlot2,First00EncodeSlot3]
  apply eq_from_slices 8 64 _ _ (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega) (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega)
  intro k hk
  interval_cases k
  all_goals simp only [slice,List.drop_append,List.take_append,take_octets,drop_octets,nil_octets,octets_length,List.length_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.drop_nil,List.take_succ_cons,List.take_zero,List.take_nil,List.nil_append,List.append_nil,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul] <;> rfl
theorem First00Selected1 : selectedPosition pinnedQueries 1 44215 = some 0 := by rfl
theorem First00Packed1 : packed pinnedParsed pinnedQueries 1 44215 = some (slice proofBytes 10535 128) := by
  exact packed_first_selected _ _ 1 44215 0 (by omega) First00Selected1
theorem First00Decode1 : MixedLeafDecoder.decodeC2 (slice proofBytes 10535 128) = some First00C2 := by
  rw [leaf1_0Payload]
  apply (MixedLeafDecoder.decodeC2_eq_some_iff _ _).mpr
  rfl
def First00Slot0 : Fin 29 → WideExact := ![(word 1394404348 0 0 0 0 0 0 0),(word 371826749 0 0 0 0 0 0 0),(word 1015855832 0 0 0 0 0 0 0),(word 256684996 0 0 0 0 0 0 0),(word 1311116385 0 0 0 0 0 0 0),(word 425844574 0 0 0 0 0 0 0),(word 957303834 0 0 0 0 0 0 0),(word 1532255589 0 0 0 0 0 0 0),(word 447760132 0 0 0 0 0 0 0),(word 1290167810 0 0 0 0 0 0 0),(word 793344289 0 0 0 0 0 0 0),(word 139466608 0 0 0 0 0 0 0),(word 1562590686 0 0 0 0 0 0 0),(word 260345198 0 0 0 0 0 0 0),(word 419765019 0 0 0 0 0 0 0),(word 1762374893 0 0 0 0 0 0 0),(word 380619623 0 0 0 0 0 0 0),(word 851758858 0 0 0 0 0 0 0),(word 1518336140 0 0 0 0 0 0 0),(word 1270769767 0 0 0 0 0 0 0),(word 447108279 0 0 0 0 0 0 0),(word 1318660700 0 0 0 0 0 0 0),(word 680090812 0 0 0 0 0 0 0),(word 764079352 0 0 0 0 0 0 0),(word 2073562048 0 0 0 0 0 0 0),(word 2091193231 0 0 0 0 0 0 0),(word 1882554993 1771558810 907145534 269773124 0 0 0 0),(word 1918173085 2068984933 2794920 324458405 0 0 0 0),(word 409022457 1304670245 1326931185 462621732 0 0 0 0)]
theorem First00Word0 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨44215,by omega⟩ : Fin 262144) 0)) = First00Slot0 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First00Packed0 First00Packed1 First00Decode0 First00Decode1 0]
  funext l
  fin_cases l <;> rfl
def First00Slot1 : Fin 29 → WideExact := ![(word 1071530157 0 0 0 0 0 0 0),(word 759442301 0 0 0 0 0 0 0),(word 399406180 0 0 0 0 0 0 0),(word 390655451 0 0 0 0 0 0 0),(word 1173008406 0 0 0 0 0 0 0),(word 590570171 0 0 0 0 0 0 0),(word 1536589745 0 0 0 0 0 0 0),(word 1270976281 0 0 0 0 0 0 0),(word 64159246 0 0 0 0 0 0 0),(word 1505883638 0 0 0 0 0 0 0),(word 306869981 0 0 0 0 0 0 0),(word 281252566 0 0 0 0 0 0 0),(word 651230387 0 0 0 0 0 0 0),(word 1592420952 0 0 0 0 0 0 0),(word 1541186249 0 0 0 0 0 0 0),(word 1225512326 0 0 0 0 0 0 0),(word 929455875 0 0 0 0 0 0 0),(word 637499917 0 0 0 0 0 0 0),(word 997771140 0 0 0 0 0 0 0),(word 1487008320 0 0 0 0 0 0 0),(word 1853472516 0 0 0 0 0 0 0),(word 855249868 0 0 0 0 0 0 0),(word 642759746 0 0 0 0 0 0 0),(word 843670006 0 0 0 0 0 0 0),(word 2053012260 0 0 0 0 0 0 0),(word 981259814 0 0 0 0 0 0 0),(word 926961603 1830739901 636834609 117369970 0 0 0 0),(word 1248104187 290495046 100936191 370867146 0 0 0 0),(word 516960859 1400415265 1780496250 1586822822 0 0 0 0)]
theorem First00Word1 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨44215,by omega⟩ : Fin 262144) 1)) = First00Slot1 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First00Packed0 First00Packed1 First00Decode0 First00Decode1 1]
  funext l
  fin_cases l <;> rfl
def First00Slot2 : Fin 29 → WideExact := ![(word 1069200610 0 0 0 0 0 0 0),(word 1313740949 0 0 0 0 0 0 0),(word 1667217854 0 0 0 0 0 0 0),(word 1328526297 0 0 0 0 0 0 0),(word 1632387178 0 0 0 0 0 0 0),(word 495265836 0 0 0 0 0 0 0),(word 1005200449 0 0 0 0 0 0 0),(word 542693320 0 0 0 0 0 0 0),(word 33990244 0 0 0 0 0 0 0),(word 497010728 0 0 0 0 0 0 0),(word 1493539531 0 0 0 0 0 0 0),(word 1270770109 0 0 0 0 0 0 0),(word 772220308 0 0 0 0 0 0 0),(word 1660004669 0 0 0 0 0 0 0),(word 370902014 0 0 0 0 0 0 0),(word 1202554491 0 0 0 0 0 0 0),(word 1038196666 0 0 0 0 0 0 0),(word 893886765 0 0 0 0 0 0 0),(word 994259979 0 0 0 0 0 0 0),(word 1034655373 0 0 0 0 0 0 0),(word 1155834426 0 0 0 0 0 0 0),(word 109736769 0 0 0 0 0 0 0),(word 1874661514 0 0 0 0 0 0 0),(word 1082438912 0 0 0 0 0 0 0),(word 2028822132 0 0 0 0 0 0 0),(word 9487069 0 0 0 0 0 0 0),(word 325305344 2024518767 710427312 243100611 0 0 0 0),(word 1120806679 1105945918 1377623905 1039550567 0 0 0 0),(word 1865633615 945347994 1517871896 327029392 0 0 0 0)]
theorem First00Word2 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨44215,by omega⟩ : Fin 262144) 2)) = First00Slot2 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First00Packed0 First00Packed1 First00Decode0 First00Decode1 2]
  funext l
  fin_cases l <;> rfl
def First00Slot3 : Fin 29 → WideExact := ![(word 1963386660 0 0 0 0 0 0 0),(word 1857957514 0 0 0 0 0 0 0),(word 192601545 0 0 0 0 0 0 0),(word 228380814 0 0 0 0 0 0 0),(word 188221943 0 0 0 0 0 0 0),(word 1663370759 0 0 0 0 0 0 0),(word 976997208 0 0 0 0 0 0 0),(word 1372686187 0 0 0 0 0 0 0),(word 574823810 0 0 0 0 0 0 0),(word 644959857 0 0 0 0 0 0 0),(word 1374579655 0 0 0 0 0 0 0),(word 534665877 0 0 0 0 0 0 0),(word 1926861377 0 0 0 0 0 0 0),(word 712314397 0 0 0 0 0 0 0),(word 590833426 0 0 0 0 0 0 0),(word 531495543 0 0 0 0 0 0 0),(word 1042300038 0 0 0 0 0 0 0),(word 1317171271 0 0 0 0 0 0 0),(word 648523913 0 0 0 0 0 0 0),(word 89571326 0 0 0 0 0 0 0),(word 769756088 0 0 0 0 0 0 0),(word 1825193269 0 0 0 0 0 0 0),(word 332015810 0 0 0 0 0 0 0),(word 1385033401 0 0 0 0 0 0 0),(word 832865872 0 0 0 0 0 0 0),(word 1327365540 0 0 0 0 0 0 0),(word 1829672158 1397702409 584259540 1785136530 0 0 0 0),(word 540569912 915596853 20787070 343716728 0 0 0 0),(word 576964923 211378692 1891985713 499983532 0 0 0 0)]
theorem First00Word3 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨44215,by omega⟩ : Fin 262144) 3)) = First00Slot3 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First00Packed0 First00Packed1 First00Decode0 First00Decode1 3]
  funext l
  fin_cases l <;> rfl
#print axioms First00Decode0
#print axioms First00Decode1
#print axioms First00Word0
#print axioms First00Word1
#print axioms First00Word2
#print axioms First00Word3
end AspisRefine.PinnedArithmetic
