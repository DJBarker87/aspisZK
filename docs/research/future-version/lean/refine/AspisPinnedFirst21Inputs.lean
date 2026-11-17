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
def First21C1 : MixedLeafEncoding.C1 := ![(![119462292,1689837976,926909307,433707374,514253979,1615586636,1408804708,1150818946,1816448493,672089433,904775167,121934865,612167349,111589248,372806464,139734823,1304129286,1331227780,186778017,926720675,110835114,216698067,1377355777,2071700466,1355377137,912927897],⟨⟨718499758,1588869328⟩,⟨1221076202,1284906481⟩⟩),(![1990371621,1043310599,1833533072,590863762,1463879087,467593208,1318713588,627227263,732551038,330154661,1034265650,251221085,1920115582,1050851344,884315497,528197834,1318576216,2126572377,383462838,53881010,824510961,392589789,2083357532,1270042741,326874178,1901634852],⟨⟨1546007900,227600622⟩,⟨1970856552,1970194433⟩⟩),(![1357848114,1926640976,1583347689,2106655796,622267602,1185240162,1768153676,1468439146,1875994374,1924619802,144439701,1739165300,1981061042,1013587864,1358054119,573109361,1116783459,1713229657,566460457,98907975,1620297879,79428992,594045972,1408220671,1662021864,924402148],⟨⟨93916805,1690641487⟩,⟨1830129955,920063455⟩⟩),(![285946297,446871804,1217976390,1318958233,865757702,1637988655,1216523725,77671947,344906223,1462895421,162264694,1668275047,2076955474,1772503303,2125003156,87636852,1950288932,1871363204,1490283032,1100180139,322087540,1485950264,831071300,90650001,408387719,1740480024],⟨⟨1478895671,592397010⟩,⟨1929876004,2088493171⟩⟩)]
def First21C2 : MixedLeafEncoding.C2 := ![![⟨⟨785632856,1898046048⟩,⟨381043500,2017725290⟩⟩,⟨⟨839931838,1703173667⟩,⟨962294262,2011903590⟩⟩],![⟨⟨670297840,335072181⟩,⟨1305470286,1624022777⟩⟩,⟨⟨896687813,2033228576⟩,⟨498806847,1930322846⟩⟩],![⟨⟨2112539989,468919701⟩,⟨1939738141,566591058⟩⟩,⟨⟨2138167432,1557144077⟩,⟨1420713557,22998917⟩⟩],![⟨⟨626628549,189324724⟩,⟨690646333,302055054⟩⟩,⟨⟨1310127156,187016595⟩,⟨663597027,669534428⟩⟩]]
theorem First21Selected0 : selectedPosition pinnedQueries 0 187875 = some 21 := by rfl
theorem First21Packed0 : packed pinnedParsed pinnedQueries 0 187875 = some (slice proofBytes 27527 480) := by
  exact packed_first_selected _ _ 0 187875 21 (by omega) First21Selected0
theorem First21Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 27527 480) = some First21C1 := by
  rw [leaf0_21Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  rfl
theorem First21Selected1 : selectedPosition pinnedQueries 1 187875 = some 21 := by rfl
theorem First21Packed1 : packed pinnedParsed pinnedQueries 1 187875 = some (slice proofBytes 28007 128) := by
  exact packed_first_selected _ _ 1 187875 21 (by omega) First21Selected1
theorem First21Decode1 : MixedLeafDecoder.decodeC2 (slice proofBytes 28007 128) = some First21C2 := by
  rw [leaf1_21Payload]
  apply (MixedLeafDecoder.decodeC2_eq_some_iff _ _).mpr
  rfl
def First21Slot0 : Fin 29 → WideExact := ![(word 119462292 0 0 0 0 0 0 0),(word 1689837976 0 0 0 0 0 0 0),(word 926909307 0 0 0 0 0 0 0),(word 433707374 0 0 0 0 0 0 0),(word 514253979 0 0 0 0 0 0 0),(word 1615586636 0 0 0 0 0 0 0),(word 1408804708 0 0 0 0 0 0 0),(word 1150818946 0 0 0 0 0 0 0),(word 1816448493 0 0 0 0 0 0 0),(word 672089433 0 0 0 0 0 0 0),(word 904775167 0 0 0 0 0 0 0),(word 121934865 0 0 0 0 0 0 0),(word 612167349 0 0 0 0 0 0 0),(word 111589248 0 0 0 0 0 0 0),(word 372806464 0 0 0 0 0 0 0),(word 139734823 0 0 0 0 0 0 0),(word 1304129286 0 0 0 0 0 0 0),(word 1331227780 0 0 0 0 0 0 0),(word 186778017 0 0 0 0 0 0 0),(word 926720675 0 0 0 0 0 0 0),(word 110835114 0 0 0 0 0 0 0),(word 216698067 0 0 0 0 0 0 0),(word 1377355777 0 0 0 0 0 0 0),(word 2071700466 0 0 0 0 0 0 0),(word 1355377137 0 0 0 0 0 0 0),(word 912927897 0 0 0 0 0 0 0),(word 785632856 1898046048 381043500 2017725290 0 0 0 0),(word 839931838 1703173667 962294262 2011903590 0 0 0 0),(word 718499758 1588869328 1221076202 1284906481 0 0 0 0)]
theorem First21Word0 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨187875,by omega⟩ : Fin 262144) 0)) = First21Slot0 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First21Packed0 First21Packed1 First21Decode0 First21Decode1 0]
  funext l
  fin_cases l <;> rfl
def First21Slot1 : Fin 29 → WideExact := ![(word 1990371621 0 0 0 0 0 0 0),(word 1043310599 0 0 0 0 0 0 0),(word 1833533072 0 0 0 0 0 0 0),(word 590863762 0 0 0 0 0 0 0),(word 1463879087 0 0 0 0 0 0 0),(word 467593208 0 0 0 0 0 0 0),(word 1318713588 0 0 0 0 0 0 0),(word 627227263 0 0 0 0 0 0 0),(word 732551038 0 0 0 0 0 0 0),(word 330154661 0 0 0 0 0 0 0),(word 1034265650 0 0 0 0 0 0 0),(word 251221085 0 0 0 0 0 0 0),(word 1920115582 0 0 0 0 0 0 0),(word 1050851344 0 0 0 0 0 0 0),(word 884315497 0 0 0 0 0 0 0),(word 528197834 0 0 0 0 0 0 0),(word 1318576216 0 0 0 0 0 0 0),(word 2126572377 0 0 0 0 0 0 0),(word 383462838 0 0 0 0 0 0 0),(word 53881010 0 0 0 0 0 0 0),(word 824510961 0 0 0 0 0 0 0),(word 392589789 0 0 0 0 0 0 0),(word 2083357532 0 0 0 0 0 0 0),(word 1270042741 0 0 0 0 0 0 0),(word 326874178 0 0 0 0 0 0 0),(word 1901634852 0 0 0 0 0 0 0),(word 670297840 335072181 1305470286 1624022777 0 0 0 0),(word 896687813 2033228576 498806847 1930322846 0 0 0 0),(word 1546007900 227600622 1970856552 1970194433 0 0 0 0)]
theorem First21Word1 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨187875,by omega⟩ : Fin 262144) 1)) = First21Slot1 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First21Packed0 First21Packed1 First21Decode0 First21Decode1 1]
  funext l
  fin_cases l <;> rfl
def First21Slot2 : Fin 29 → WideExact := ![(word 1357848114 0 0 0 0 0 0 0),(word 1926640976 0 0 0 0 0 0 0),(word 1583347689 0 0 0 0 0 0 0),(word 2106655796 0 0 0 0 0 0 0),(word 622267602 0 0 0 0 0 0 0),(word 1185240162 0 0 0 0 0 0 0),(word 1768153676 0 0 0 0 0 0 0),(word 1468439146 0 0 0 0 0 0 0),(word 1875994374 0 0 0 0 0 0 0),(word 1924619802 0 0 0 0 0 0 0),(word 144439701 0 0 0 0 0 0 0),(word 1739165300 0 0 0 0 0 0 0),(word 1981061042 0 0 0 0 0 0 0),(word 1013587864 0 0 0 0 0 0 0),(word 1358054119 0 0 0 0 0 0 0),(word 573109361 0 0 0 0 0 0 0),(word 1116783459 0 0 0 0 0 0 0),(word 1713229657 0 0 0 0 0 0 0),(word 566460457 0 0 0 0 0 0 0),(word 98907975 0 0 0 0 0 0 0),(word 1620297879 0 0 0 0 0 0 0),(word 79428992 0 0 0 0 0 0 0),(word 594045972 0 0 0 0 0 0 0),(word 1408220671 0 0 0 0 0 0 0),(word 1662021864 0 0 0 0 0 0 0),(word 924402148 0 0 0 0 0 0 0),(word 2112539989 468919701 1939738141 566591058 0 0 0 0),(word 2138167432 1557144077 1420713557 22998917 0 0 0 0),(word 93916805 1690641487 1830129955 920063455 0 0 0 0)]
theorem First21Word2 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨187875,by omega⟩ : Fin 262144) 2)) = First21Slot2 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First21Packed0 First21Packed1 First21Decode0 First21Decode1 2]
  funext l
  fin_cases l <;> rfl
def First21Slot3 : Fin 29 → WideExact := ![(word 285946297 0 0 0 0 0 0 0),(word 446871804 0 0 0 0 0 0 0),(word 1217976390 0 0 0 0 0 0 0),(word 1318958233 0 0 0 0 0 0 0),(word 865757702 0 0 0 0 0 0 0),(word 1637988655 0 0 0 0 0 0 0),(word 1216523725 0 0 0 0 0 0 0),(word 77671947 0 0 0 0 0 0 0),(word 344906223 0 0 0 0 0 0 0),(word 1462895421 0 0 0 0 0 0 0),(word 162264694 0 0 0 0 0 0 0),(word 1668275047 0 0 0 0 0 0 0),(word 2076955474 0 0 0 0 0 0 0),(word 1772503303 0 0 0 0 0 0 0),(word 2125003156 0 0 0 0 0 0 0),(word 87636852 0 0 0 0 0 0 0),(word 1950288932 0 0 0 0 0 0 0),(word 1871363204 0 0 0 0 0 0 0),(word 1490283032 0 0 0 0 0 0 0),(word 1100180139 0 0 0 0 0 0 0),(word 322087540 0 0 0 0 0 0 0),(word 1485950264 0 0 0 0 0 0 0),(word 831071300 0 0 0 0 0 0 0),(word 90650001 0 0 0 0 0 0 0),(word 408387719 0 0 0 0 0 0 0),(word 1740480024 0 0 0 0 0 0 0),(word 626628549 189324724 690646333 302055054 0 0 0 0),(word 1310127156 187016595 663597027 669534428 0 0 0 0),(word 1478895671 592397010 1929876004 2088493171 0 0 0 0)]
theorem First21Word3 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨187875,by omega⟩ : Fin 262144) 3)) = First21Slot3 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First21Packed0 First21Packed1 First21Decode0 First21Decode1 3]
  funext l
  fin_cases l <;> rfl
#print axioms First21Decode0
#print axioms First21Decode1
#print axioms First21Word0
#print axioms First21Word1
#print axioms First21Word2
#print axioms First21Word3
end AspisRefine.PinnedArithmetic
