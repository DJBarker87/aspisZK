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
def First02C1 : MixedLeafEncoding.C1 := ![(![2107797230,562587164,1253443816,130744092,2045592531,1356532273,845560862,167050192,1679221445,1060827289,938476044,1648593195,594960168,1796387876,1890470700,58211175,708451801,1547160855,15083665,946712651,261501613,1534808671,1287153125,461244717,90396379,459204701],⟨⟨1593246676,1005816296⟩,⟨363416148,790642176⟩⟩),(![1382799589,1967385233,396948999,486711438,12727828,1525661515,463084398,880385004,579202706,1812041338,2131521870,231770150,527284227,1273218344,906603204,1482159232,1040836578,1154164775,1997674440,960375450,710051921,1305015177,1178906650,1113011970,1771179484,351214530],⟨⟨539234995,1357377259⟩,⟨466702223,1626401030⟩⟩),(![977822206,873340037,664193383,530259172,2008873430,1749596763,1843379924,376883089,1758840452,555958412,1524769624,1242655475,1788029120,611320336,2021671652,2122539353,1783284887,549168081,914572372,1982664551,1620227203,463403729,1621589424,1326711194,836066133,935916647],⟨⟨1225882697,1868844736⟩,⟨2117550930,185661937⟩⟩),(![1233554664,1296281363,335646662,1203655153,1373566400,617433504,1015659919,355507324,551769186,1493676673,1202535666,727741081,2121767139,1054325689,1678556187,923759813,1222113919,1704872907,2048399061,1634831792,1843933458,17396917,565189400,475026168,383746998,2060679031],⟨⟨328636364,960660620⟩,⟨788483218,1449848877⟩⟩)]
def First02C2 : MixedLeafEncoding.C2 := ![![⟨⟨814502306,303042363⟩,⟨573153291,1353167929⟩⟩,⟨⟨1288184516,652045392⟩,⟨1303308311,1843595804⟩⟩],![⟨⟨1155504834,1134425916⟩,⟨7484216,114522176⟩⟩,⟨⟨9258295,849147140⟩,⟨964411910,1279309279⟩⟩],![⟨⟨1082768905,565297365⟩,⟨545363608,1382360689⟩⟩,⟨⟨447641622,755368262⟩,⟨669256816,183667359⟩⟩],![⟨⟨1679273955,654784509⟩,⟨800498804,1053000374⟩⟩,⟨⟨674337782,562330235⟩,⟨1704113708,724520539⟩⟩]]
theorem First02Selected0 : selectedPosition pinnedQueries 0 18985 = some 2 := by rfl
theorem First02Packed0 : packed pinnedParsed pinnedQueries 0 18985 = some (slice proofBytes 11719 480) := by
  exact packed_first_selected _ _ 0 18985 2 (by omega) First02Selected0
theorem First02Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 11719 480) = some First02C1 := by
  rw [leaf0_2Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  rfl
theorem First02Selected1 : selectedPosition pinnedQueries 1 18985 = some 2 := by rfl
theorem First02Packed1 : packed pinnedParsed pinnedQueries 1 18985 = some (slice proofBytes 12199 128) := by
  exact packed_first_selected _ _ 1 18985 2 (by omega) First02Selected1
theorem First02Decode1 : MixedLeafDecoder.decodeC2 (slice proofBytes 12199 128) = some First02C2 := by
  rw [leaf1_2Payload]
  apply (MixedLeafDecoder.decodeC2_eq_some_iff _ _).mpr
  rfl
def First02Slot0 : Fin 29 → WideExact := ![(word 2107797230 0 0 0 0 0 0 0),(word 562587164 0 0 0 0 0 0 0),(word 1253443816 0 0 0 0 0 0 0),(word 130744092 0 0 0 0 0 0 0),(word 2045592531 0 0 0 0 0 0 0),(word 1356532273 0 0 0 0 0 0 0),(word 845560862 0 0 0 0 0 0 0),(word 167050192 0 0 0 0 0 0 0),(word 1679221445 0 0 0 0 0 0 0),(word 1060827289 0 0 0 0 0 0 0),(word 938476044 0 0 0 0 0 0 0),(word 1648593195 0 0 0 0 0 0 0),(word 594960168 0 0 0 0 0 0 0),(word 1796387876 0 0 0 0 0 0 0),(word 1890470700 0 0 0 0 0 0 0),(word 58211175 0 0 0 0 0 0 0),(word 708451801 0 0 0 0 0 0 0),(word 1547160855 0 0 0 0 0 0 0),(word 15083665 0 0 0 0 0 0 0),(word 946712651 0 0 0 0 0 0 0),(word 261501613 0 0 0 0 0 0 0),(word 1534808671 0 0 0 0 0 0 0),(word 1287153125 0 0 0 0 0 0 0),(word 461244717 0 0 0 0 0 0 0),(word 90396379 0 0 0 0 0 0 0),(word 459204701 0 0 0 0 0 0 0),(word 814502306 303042363 573153291 1353167929 0 0 0 0),(word 1288184516 652045392 1303308311 1843595804 0 0 0 0),(word 1593246676 1005816296 363416148 790642176 0 0 0 0)]
theorem First02Word0 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨18985,by omega⟩ : Fin 262144) 0)) = First02Slot0 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First02Packed0 First02Packed1 First02Decode0 First02Decode1 0]
  funext l
  fin_cases l <;> rfl
def First02Slot1 : Fin 29 → WideExact := ![(word 1382799589 0 0 0 0 0 0 0),(word 1967385233 0 0 0 0 0 0 0),(word 396948999 0 0 0 0 0 0 0),(word 486711438 0 0 0 0 0 0 0),(word 12727828 0 0 0 0 0 0 0),(word 1525661515 0 0 0 0 0 0 0),(word 463084398 0 0 0 0 0 0 0),(word 880385004 0 0 0 0 0 0 0),(word 579202706 0 0 0 0 0 0 0),(word 1812041338 0 0 0 0 0 0 0),(word 2131521870 0 0 0 0 0 0 0),(word 231770150 0 0 0 0 0 0 0),(word 527284227 0 0 0 0 0 0 0),(word 1273218344 0 0 0 0 0 0 0),(word 906603204 0 0 0 0 0 0 0),(word 1482159232 0 0 0 0 0 0 0),(word 1040836578 0 0 0 0 0 0 0),(word 1154164775 0 0 0 0 0 0 0),(word 1997674440 0 0 0 0 0 0 0),(word 960375450 0 0 0 0 0 0 0),(word 710051921 0 0 0 0 0 0 0),(word 1305015177 0 0 0 0 0 0 0),(word 1178906650 0 0 0 0 0 0 0),(word 1113011970 0 0 0 0 0 0 0),(word 1771179484 0 0 0 0 0 0 0),(word 351214530 0 0 0 0 0 0 0),(word 1155504834 1134425916 7484216 114522176 0 0 0 0),(word 9258295 849147140 964411910 1279309279 0 0 0 0),(word 539234995 1357377259 466702223 1626401030 0 0 0 0)]
theorem First02Word1 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨18985,by omega⟩ : Fin 262144) 1)) = First02Slot1 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First02Packed0 First02Packed1 First02Decode0 First02Decode1 1]
  funext l
  fin_cases l <;> rfl
def First02Slot2 : Fin 29 → WideExact := ![(word 977822206 0 0 0 0 0 0 0),(word 873340037 0 0 0 0 0 0 0),(word 664193383 0 0 0 0 0 0 0),(word 530259172 0 0 0 0 0 0 0),(word 2008873430 0 0 0 0 0 0 0),(word 1749596763 0 0 0 0 0 0 0),(word 1843379924 0 0 0 0 0 0 0),(word 376883089 0 0 0 0 0 0 0),(word 1758840452 0 0 0 0 0 0 0),(word 555958412 0 0 0 0 0 0 0),(word 1524769624 0 0 0 0 0 0 0),(word 1242655475 0 0 0 0 0 0 0),(word 1788029120 0 0 0 0 0 0 0),(word 611320336 0 0 0 0 0 0 0),(word 2021671652 0 0 0 0 0 0 0),(word 2122539353 0 0 0 0 0 0 0),(word 1783284887 0 0 0 0 0 0 0),(word 549168081 0 0 0 0 0 0 0),(word 914572372 0 0 0 0 0 0 0),(word 1982664551 0 0 0 0 0 0 0),(word 1620227203 0 0 0 0 0 0 0),(word 463403729 0 0 0 0 0 0 0),(word 1621589424 0 0 0 0 0 0 0),(word 1326711194 0 0 0 0 0 0 0),(word 836066133 0 0 0 0 0 0 0),(word 935916647 0 0 0 0 0 0 0),(word 1082768905 565297365 545363608 1382360689 0 0 0 0),(word 447641622 755368262 669256816 183667359 0 0 0 0),(word 1225882697 1868844736 2117550930 185661937 0 0 0 0)]
theorem First02Word2 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨18985,by omega⟩ : Fin 262144) 2)) = First02Slot2 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First02Packed0 First02Packed1 First02Decode0 First02Decode1 2]
  funext l
  fin_cases l <;> rfl
def First02Slot3 : Fin 29 → WideExact := ![(word 1233554664 0 0 0 0 0 0 0),(word 1296281363 0 0 0 0 0 0 0),(word 335646662 0 0 0 0 0 0 0),(word 1203655153 0 0 0 0 0 0 0),(word 1373566400 0 0 0 0 0 0 0),(word 617433504 0 0 0 0 0 0 0),(word 1015659919 0 0 0 0 0 0 0),(word 355507324 0 0 0 0 0 0 0),(word 551769186 0 0 0 0 0 0 0),(word 1493676673 0 0 0 0 0 0 0),(word 1202535666 0 0 0 0 0 0 0),(word 727741081 0 0 0 0 0 0 0),(word 2121767139 0 0 0 0 0 0 0),(word 1054325689 0 0 0 0 0 0 0),(word 1678556187 0 0 0 0 0 0 0),(word 923759813 0 0 0 0 0 0 0),(word 1222113919 0 0 0 0 0 0 0),(word 1704872907 0 0 0 0 0 0 0),(word 2048399061 0 0 0 0 0 0 0),(word 1634831792 0 0 0 0 0 0 0),(word 1843933458 0 0 0 0 0 0 0),(word 17396917 0 0 0 0 0 0 0),(word 565189400 0 0 0 0 0 0 0),(word 475026168 0 0 0 0 0 0 0),(word 383746998 0 0 0 0 0 0 0),(word 2060679031 0 0 0 0 0 0 0),(word 1679273955 654784509 800498804 1053000374 0 0 0 0),(word 674337782 562330235 1704113708 724520539 0 0 0 0),(word 328636364 960660620 788483218 1449848877 0 0 0 0)]
theorem First02Word3 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨18985,by omega⟩ : Fin 262144) 3)) = First02Slot3 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First02Packed0 First02Packed1 First02Decode0 First02Decode1 3]
  funext l
  fin_cases l <;> rfl
#print axioms First02Decode0
#print axioms First02Decode1
#print axioms First02Word0
#print axioms First02Word1
#print axioms First02Word2
#print axioms First02Word3
end AspisRefine.PinnedArithmetic
