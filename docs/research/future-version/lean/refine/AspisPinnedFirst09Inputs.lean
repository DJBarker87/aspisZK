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
theorem First09Selected0 : selectedPosition pinnedQueries 0 252643 = some 9 := by rfl
theorem First09Packed0 : packed pinnedParsed pinnedQueries 0 252643 = some (slice proofBytes 17543 480) := by
  exact packed_first_selected _ _ 0 252643 9 (by omega) First09Selected0
theorem First09Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 17543 480) = some First09C1 := by
  rw [leaf0_9Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  rfl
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
