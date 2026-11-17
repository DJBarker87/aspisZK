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
def First09C1 : MixedLeafEncoding.C1 := ![(![1708904764,1072723908,613368148,1777761211,891874541,15348177,22757098,1354959642,1946657582,1645963748,486026816,392013892,1321467057,598517798,593984408,1578041179,1822353660,2095467881,1267460654,1462994848,1533323050,1685348084,2017588415,817631593,698461779,210638712],⟨⟨827883603,960877199⟩,⟨1167319891,253197451⟩⟩),(![269179978,954663916,341597061,1018315152,1858419318,1476077460,1144529925,789489362,792073518,932720693,1096331550,356710875,1773699849,84371065,2127830544,970696729,1388911643,1163145299,687522048,52273516,1324217072,1300643303,22309150,303223925,226892355,1495023658],⟨⟨1042890526,1792551515⟩,⟨338417307,1484112534⟩⟩),(![1684312074,157569973,654391454,2099142543,1432362874,1253799924,1380565232,1440433620,218812445,1593031483,1903166436,856763986,1584373348,45738517,797465888,416491258,1040564462,620617510,2068830963,90126436,125692700,1509504019,1909401904,50119409,1556098555,998147160],⟨⟨2129578151,2113081146⟩,⟨842258628,1426462818⟩⟩),(![415327855,1496427774,1040976462,1425224195,1489653207,1216239352,586193309,436894225,1360404359,636523224,1827557573,2050715220,1607549840,631669738,1767854099,1268842697,832425191,1256887205,1291775558,585594327,177611462,1680433833,896311998,1572664035,2090517029,1534043770],⟨⟨1131366063,1978664099⟩,⟨245877548,1280097250⟩⟩)]
def First09C2 : MixedLeafEncoding.C2 := ![![⟨⟨544870559,790671743⟩,⟨145762146,141680409⟩⟩,⟨⟨576693516,2104250200⟩,⟨1352162124,1170466242⟩⟩],![⟨⟨123043420,504006802⟩,⟨1364801921,1404111395⟩⟩,⟨⟨1989856944,1309955295⟩,⟨482752086,1758827485⟩⟩],![⟨⟨1493092429,1977070318⟩,⟨1456204889,1951666246⟩⟩,⟨⟨2102490049,1288569295⟩,⟨1325962268,1978281339⟩⟩],![⟨⟨991082425,1370429656⟩,⟨1710592964,82421833⟩⟩,⟨⟨1753629552,283566130⟩,⟨489839188,332637150⟩⟩]]
theorem First09EncodeSlot0 : MixedLeafEncoding.encodeC1Slot (First09C1 0) = octets [60,209,219,101,196,119,240,63,84,65,143,36,187,123,246,105,237,236,40,53,209,49,234,0,234,62,91,1,26,11,195,80,46,163,7,116,228,105,27,98,64,46,248,28,68,168,93,23,177,252,195,78,38,168,172,35,152,123,103,35,91,255,14,94,252,232,158,108,105,77,230,124,46,234,139,75,160,135,51,87,42,167,100,91,244,94,116,100,191,244,65,120,105,17,188,48,83,174,161,41,120,23,142,12,83,128,88,49,143,210,69,57,83,227,147,69,139,124,23,15] := by rfl
theorem First09EncodeSlot1 : MixedLeafEncoding.encodeC1Slot (First09C1 1) = octets [74,92,11,16,236,3,231,56,133,91,92,20,144,65,178,60,118,58,197,110,148,39,251,87,5,36,56,68,210,166,14,47,46,21,54,47,53,48,152,55,30,177,88,65,219,249,66,21,9,131,184,105,121,102,7,5,16,30,212,126,25,168,219,57,27,28,201,82,83,48,84,69,0,193,250,40,108,161,29,3,240,242,237,78,231,61,134,77,30,105,84,1,117,212,18,18,67,26,134,13,42,64,28,89,30,63,41,62,91,42,216,106,155,214,43,20,150,194,117,88] := by rfl
theorem First09EncodeSlot2 : MixedLeafEncoding.encodeC1Slot (First09C1 2) = octets [10,144,100,100,181,83,100,9,158,56,1,39,143,95,30,125,122,31,96,85,244,119,187,74,240,192,73,82,212,69,219,85,29,208,10,13,59,187,243,94,228,3,112,113,82,46,17,51,100,158,111,94,21,234,185,2,32,93,136,47,250,38,211,24,238,192,5,62,38,223,253,36,243,218,79,123,100,56,95,5,28,235,125,7,19,52,249,89,48,41,207,113,241,194,252,2,251,45,192,92,88,132,126,59,167,200,238,126,58,15,243,125,196,216,51,50,98,24,6,85] := by rfl
theorem First09EncodeSlot3 : MixedLeafEncoding.encodeC1Slot (First09C1 3) = octets [111,102,193,24,254,172,49,89,78,10,12,62,3,50,243,84,215,77,202,88,248,86,126,72,157,153,240,34,17,122,10,26,135,31,22,81,216,146,240,37,197,80,238,108,84,110,59,122,144,67,209,95,234,131,166,37,19,80,95,105,201,0,161,75,231,204,157,49,165,147,234,74,70,238,254,76,215,117,231,34,198,34,150,10,169,98,41,100,190,162,108,53,227,242,188,93,37,194,154,124,122,166,111,91,175,70,111,67,163,4,240,117,44,203,167,14,226,187,76,76] := by rfl
theorem First09Selected0 : selectedPosition pinnedQueries 0 252643 = some 9 := by rfl
theorem First09Packed0 : packed pinnedParsed pinnedQueries 0 252643 = some (slice proofBytes 17543 480) := by
  exact packed_first_selected _ _ 0 252643 9 (by omega) First09Selected0
theorem First09Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 17543 480) = some First09C1 := by
  rw [leaf0_9Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  change MixedLeafEncoding.encodeC1Slot (First09C1 0) ++ (MixedLeafEncoding.encodeC1Slot (First09C1 1) ++ (MixedLeafEncoding.encodeC1Slot (First09C1 2) ++ (MixedLeafEncoding.encodeC1Slot (First09C1 3) ++ []))) = _
  rw [First09EncodeSlot0,First09EncodeSlot1,First09EncodeSlot2,First09EncodeSlot3]
  apply eq_from_slices 8 64 _ _ (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega) (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega)
  intro k hk
  interval_cases k
  all_goals simp only [slice,List.drop_append,List.take_append,take_octets,drop_octets,nil_octets,octets_length,List.length_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.drop_nil,List.take_succ_cons,List.take_zero,List.take_nil,List.nil_append,List.append_nil,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul] <;> rfl
theorem First09Selected1 : selectedPosition pinnedQueries 1 252643 = some 9 := by rfl
theorem First09Packed1 : packed pinnedParsed pinnedQueries 1 252643 = some (slice proofBytes 18023 128) := by
  exact packed_first_selected _ _ 1 252643 9 (by omega) First09Selected1
theorem First09Decode1 : MixedLeafDecoder.decodeC2 (slice proofBytes 18023 128) = some First09C2 := by
  rw [leaf1_9Payload]
  apply (MixedLeafDecoder.decodeC2_eq_some_iff _ _).mpr
  rfl
def First09Slot0 : Fin 29 → WideExact := ![(word 1708904764 0 0 0 0 0 0 0),(word 1072723908 0 0 0 0 0 0 0),(word 613368148 0 0 0 0 0 0 0),(word 1777761211 0 0 0 0 0 0 0),(word 891874541 0 0 0 0 0 0 0),(word 15348177 0 0 0 0 0 0 0),(word 22757098 0 0 0 0 0 0 0),(word 1354959642 0 0 0 0 0 0 0),(word 1946657582 0 0 0 0 0 0 0),(word 1645963748 0 0 0 0 0 0 0),(word 486026816 0 0 0 0 0 0 0),(word 392013892 0 0 0 0 0 0 0),(word 1321467057 0 0 0 0 0 0 0),(word 598517798 0 0 0 0 0 0 0),(word 593984408 0 0 0 0 0 0 0),(word 1578041179 0 0 0 0 0 0 0),(word 1822353660 0 0 0 0 0 0 0),(word 2095467881 0 0 0 0 0 0 0),(word 1267460654 0 0 0 0 0 0 0),(word 1462994848 0 0 0 0 0 0 0),(word 1533323050 0 0 0 0 0 0 0),(word 1685348084 0 0 0 0 0 0 0),(word 2017588415 0 0 0 0 0 0 0),(word 817631593 0 0 0 0 0 0 0),(word 698461779 0 0 0 0 0 0 0),(word 210638712 0 0 0 0 0 0 0),(word 544870559 790671743 145762146 141680409 0 0 0 0),(word 576693516 2104250200 1352162124 1170466242 0 0 0 0),(word 827883603 960877199 1167319891 253197451 0 0 0 0)]
theorem First09Word0 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨252643,by omega⟩ : Fin 262144) 0)) = First09Slot0 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First09Packed0 First09Packed1 First09Decode0 First09Decode1 0]
  funext l
  fin_cases l <;> rfl
def First09Slot1 : Fin 29 → WideExact := ![(word 269179978 0 0 0 0 0 0 0),(word 954663916 0 0 0 0 0 0 0),(word 341597061 0 0 0 0 0 0 0),(word 1018315152 0 0 0 0 0 0 0),(word 1858419318 0 0 0 0 0 0 0),(word 1476077460 0 0 0 0 0 0 0),(word 1144529925 0 0 0 0 0 0 0),(word 789489362 0 0 0 0 0 0 0),(word 792073518 0 0 0 0 0 0 0),(word 932720693 0 0 0 0 0 0 0),(word 1096331550 0 0 0 0 0 0 0),(word 356710875 0 0 0 0 0 0 0),(word 1773699849 0 0 0 0 0 0 0),(word 84371065 0 0 0 0 0 0 0),(word 2127830544 0 0 0 0 0 0 0),(word 970696729 0 0 0 0 0 0 0),(word 1388911643 0 0 0 0 0 0 0),(word 1163145299 0 0 0 0 0 0 0),(word 687522048 0 0 0 0 0 0 0),(word 52273516 0 0 0 0 0 0 0),(word 1324217072 0 0 0 0 0 0 0),(word 1300643303 0 0 0 0 0 0 0),(word 22309150 0 0 0 0 0 0 0),(word 303223925 0 0 0 0 0 0 0),(word 226892355 0 0 0 0 0 0 0),(word 1495023658 0 0 0 0 0 0 0),(word 123043420 504006802 1364801921 1404111395 0 0 0 0),(word 1989856944 1309955295 482752086 1758827485 0 0 0 0),(word 1042890526 1792551515 338417307 1484112534 0 0 0 0)]
theorem First09Word1 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨252643,by omega⟩ : Fin 262144) 1)) = First09Slot1 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First09Packed0 First09Packed1 First09Decode0 First09Decode1 1]
  funext l
  fin_cases l <;> rfl
def First09Slot2 : Fin 29 → WideExact := ![(word 1684312074 0 0 0 0 0 0 0),(word 157569973 0 0 0 0 0 0 0),(word 654391454 0 0 0 0 0 0 0),(word 2099142543 0 0 0 0 0 0 0),(word 1432362874 0 0 0 0 0 0 0),(word 1253799924 0 0 0 0 0 0 0),(word 1380565232 0 0 0 0 0 0 0),(word 1440433620 0 0 0 0 0 0 0),(word 218812445 0 0 0 0 0 0 0),(word 1593031483 0 0 0 0 0 0 0),(word 1903166436 0 0 0 0 0 0 0),(word 856763986 0 0 0 0 0 0 0),(word 1584373348 0 0 0 0 0 0 0),(word 45738517 0 0 0 0 0 0 0),(word 797465888 0 0 0 0 0 0 0),(word 416491258 0 0 0 0 0 0 0),(word 1040564462 0 0 0 0 0 0 0),(word 620617510 0 0 0 0 0 0 0),(word 2068830963 0 0 0 0 0 0 0),(word 90126436 0 0 0 0 0 0 0),(word 125692700 0 0 0 0 0 0 0),(word 1509504019 0 0 0 0 0 0 0),(word 1909401904 0 0 0 0 0 0 0),(word 50119409 0 0 0 0 0 0 0),(word 1556098555 0 0 0 0 0 0 0),(word 998147160 0 0 0 0 0 0 0),(word 1493092429 1977070318 1456204889 1951666246 0 0 0 0),(word 2102490049 1288569295 1325962268 1978281339 0 0 0 0),(word 2129578151 2113081146 842258628 1426462818 0 0 0 0)]
theorem First09Word2 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨252643,by omega⟩ : Fin 262144) 2)) = First09Slot2 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First09Packed0 First09Packed1 First09Decode0 First09Decode1 2]
  funext l
  fin_cases l <;> rfl
def First09Slot3 : Fin 29 → WideExact := ![(word 415327855 0 0 0 0 0 0 0),(word 1496427774 0 0 0 0 0 0 0),(word 1040976462 0 0 0 0 0 0 0),(word 1425224195 0 0 0 0 0 0 0),(word 1489653207 0 0 0 0 0 0 0),(word 1216239352 0 0 0 0 0 0 0),(word 586193309 0 0 0 0 0 0 0),(word 436894225 0 0 0 0 0 0 0),(word 1360404359 0 0 0 0 0 0 0),(word 636523224 0 0 0 0 0 0 0),(word 1827557573 0 0 0 0 0 0 0),(word 2050715220 0 0 0 0 0 0 0),(word 1607549840 0 0 0 0 0 0 0),(word 631669738 0 0 0 0 0 0 0),(word 1767854099 0 0 0 0 0 0 0),(word 1268842697 0 0 0 0 0 0 0),(word 832425191 0 0 0 0 0 0 0),(word 1256887205 0 0 0 0 0 0 0),(word 1291775558 0 0 0 0 0 0 0),(word 585594327 0 0 0 0 0 0 0),(word 177611462 0 0 0 0 0 0 0),(word 1680433833 0 0 0 0 0 0 0),(word 896311998 0 0 0 0 0 0 0),(word 1572664035 0 0 0 0 0 0 0),(word 2090517029 0 0 0 0 0 0 0),(word 1534043770 0 0 0 0 0 0 0),(word 991082425 1370429656 1710592964 82421833 0 0 0 0),(word 1753629552 283566130 489839188 332637150 0 0 0 0),(word 1131366063 1978664099 245877548 1280097250 0 0 0 0)]
theorem First09Word3 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨252643,by omega⟩ : Fin 262144) 3)) = First09Slot3 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First09Packed0 First09Packed1 First09Decode0 First09Decode1 3]
  funext l
  fin_cases l <;> rfl
#print axioms First09Decode0
#print axioms First09Decode1
#print axioms First09Word0
#print axioms First09Word1
#print axioms First09Word2
#print axioms First09Word3
end AspisRefine.PinnedArithmetic
