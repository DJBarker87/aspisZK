import AspisPinnedTree0LeafGroup02
import AspisPinnedTree1LeafGroup02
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
def First01C1 : MixedLeafEncoding.C1 := ![(![1301448847,790693278,1285902168,1432288001,2101888908,394204439,407627172,501904861,311997651,623959147,1979460658,1704280739,1819247742,447956880,1742512996,396323365,727629238,1361991170,1314476831,1065500828,532591140,599471560,1620452227,801308460,681444713,1152152954],⟨⟨824265753,951736784⟩,⟨686888365,2030971601⟩⟩),(![1560034033,1762503605,1854863240,1852448249,364338337,720474305,2125609916,1375608358,149032628,213189099,831497245,344709216,706925258,76393603,1673484188,1336144694,1745493565,263755237,504618476,965016469,519432993,323889420,1094164352,1668129412,552088266,393391624],⟨⟨863981527,785048527⟩,⟨1003383184,1530164956⟩⟩),(![1380495763,1296897183,2094754142,2082442151,1047301055,515550987,1002274460,1492743612,1625460005,1314130422,161902148,1579399839,382117453,194087961,2032561972,776922159,1650939370,2033519414,2136518758,1946619697,1109767735,735305331,875405918,1043561125,179745962,1988531071],⟨⟨1681937766,429834551⟩,⟨1343361997,798061941⟩⟩),(![503442682,1819639025,881945594,750921080,930196498,191946232,51242007,1403176292,923666785,1305363262,1750273840,1018444158,1439413579,1944008585,881459362,1798910220,2093805584,1735042656,391960346,58153393,511671518,1827472552,419287017,200845225,1982545504,292301397],⟨⟨1928337120,1094494502⟩,⟨1468207237,1010017811⟩⟩)]
def First01C2 : MixedLeafEncoding.C2 := ![![⟨⟨1592339683,1513263162⟩,⟨655619598,754984084⟩⟩,⟨⟨818624039,1640421272⟩,⟨624640254,737238132⟩⟩],![⟨⟨672680959,1404688680⟩,⟨2027342863,596870711⟩⟩,⟨⟨1941266427,1788550484⟩,⟨773578797,1676281⟩⟩],![⟨⟨1827937363,14599828⟩,⟨1106479874,1802530252⟩⟩,⟨⟨1202723823,47598070⟩,⟨2058938651,2060128003⟩⟩],![⟨⟨385536696,127276270⟩,⟨1515554413,947604003⟩⟩,⟨⟨169492380,666750165⟩,⟨1996393069,1162192383⟩⟩]]
theorem First01Selected0 : selectedPosition pinnedQueries 0 143612 = some 1 := by rfl
theorem First01Packed0 : packed pinnedParsed pinnedQueries 0 143612 = some (slice proofBytes 10887 480) := by
  exact packed_first_selected _ _ 0 143612 1 (by omega) First01Selected0
theorem First01Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 10887 480) = some First01C1 := by
  rw [leaf0_1Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  rfl
theorem First01Selected1 : selectedPosition pinnedQueries 1 143612 = some 1 := by rfl
theorem First01Packed1 : packed pinnedParsed pinnedQueries 1 143612 = some (slice proofBytes 11367 128) := by
  exact packed_first_selected _ _ 1 143612 1 (by omega) First01Selected1
theorem First01Decode1 : MixedLeafDecoder.decodeC2 (slice proofBytes 11367 128) = some First01C2 := by
  rw [leaf1_1Payload]
  apply (MixedLeafDecoder.decodeC2_eq_some_iff _ _).mpr
  rfl
def First01Slot0 : Fin 29 → WideExact := ![(word 1301448847 0 0 0 0 0 0 0),(word 790693278 0 0 0 0 0 0 0),(word 1285902168 0 0 0 0 0 0 0),(word 1432288001 0 0 0 0 0 0 0),(word 2101888908 0 0 0 0 0 0 0),(word 394204439 0 0 0 0 0 0 0),(word 407627172 0 0 0 0 0 0 0),(word 501904861 0 0 0 0 0 0 0),(word 311997651 0 0 0 0 0 0 0),(word 623959147 0 0 0 0 0 0 0),(word 1979460658 0 0 0 0 0 0 0),(word 1704280739 0 0 0 0 0 0 0),(word 1819247742 0 0 0 0 0 0 0),(word 447956880 0 0 0 0 0 0 0),(word 1742512996 0 0 0 0 0 0 0),(word 396323365 0 0 0 0 0 0 0),(word 727629238 0 0 0 0 0 0 0),(word 1361991170 0 0 0 0 0 0 0),(word 1314476831 0 0 0 0 0 0 0),(word 1065500828 0 0 0 0 0 0 0),(word 532591140 0 0 0 0 0 0 0),(word 599471560 0 0 0 0 0 0 0),(word 1620452227 0 0 0 0 0 0 0),(word 801308460 0 0 0 0 0 0 0),(word 681444713 0 0 0 0 0 0 0),(word 1152152954 0 0 0 0 0 0 0),(word 1592339683 1513263162 655619598 754984084 0 0 0 0),(word 818624039 1640421272 624640254 737238132 0 0 0 0),(word 824265753 951736784 686888365 2030971601 0 0 0 0)]
theorem First01Word0 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨143612,by omega⟩ : Fin 262144) 0)) = First01Slot0 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First01Packed0 First01Packed1 First01Decode0 First01Decode1 0]
  funext l
  fin_cases l <;> rfl
def First01Slot1 : Fin 29 → WideExact := ![(word 1560034033 0 0 0 0 0 0 0),(word 1762503605 0 0 0 0 0 0 0),(word 1854863240 0 0 0 0 0 0 0),(word 1852448249 0 0 0 0 0 0 0),(word 364338337 0 0 0 0 0 0 0),(word 720474305 0 0 0 0 0 0 0),(word 2125609916 0 0 0 0 0 0 0),(word 1375608358 0 0 0 0 0 0 0),(word 149032628 0 0 0 0 0 0 0),(word 213189099 0 0 0 0 0 0 0),(word 831497245 0 0 0 0 0 0 0),(word 344709216 0 0 0 0 0 0 0),(word 706925258 0 0 0 0 0 0 0),(word 76393603 0 0 0 0 0 0 0),(word 1673484188 0 0 0 0 0 0 0),(word 1336144694 0 0 0 0 0 0 0),(word 1745493565 0 0 0 0 0 0 0),(word 263755237 0 0 0 0 0 0 0),(word 504618476 0 0 0 0 0 0 0),(word 965016469 0 0 0 0 0 0 0),(word 519432993 0 0 0 0 0 0 0),(word 323889420 0 0 0 0 0 0 0),(word 1094164352 0 0 0 0 0 0 0),(word 1668129412 0 0 0 0 0 0 0),(word 552088266 0 0 0 0 0 0 0),(word 393391624 0 0 0 0 0 0 0),(word 672680959 1404688680 2027342863 596870711 0 0 0 0),(word 1941266427 1788550484 773578797 1676281 0 0 0 0),(word 863981527 785048527 1003383184 1530164956 0 0 0 0)]
theorem First01Word1 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨143612,by omega⟩ : Fin 262144) 1)) = First01Slot1 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First01Packed0 First01Packed1 First01Decode0 First01Decode1 1]
  funext l
  fin_cases l <;> rfl
def First01Slot2 : Fin 29 → WideExact := ![(word 1380495763 0 0 0 0 0 0 0),(word 1296897183 0 0 0 0 0 0 0),(word 2094754142 0 0 0 0 0 0 0),(word 2082442151 0 0 0 0 0 0 0),(word 1047301055 0 0 0 0 0 0 0),(word 515550987 0 0 0 0 0 0 0),(word 1002274460 0 0 0 0 0 0 0),(word 1492743612 0 0 0 0 0 0 0),(word 1625460005 0 0 0 0 0 0 0),(word 1314130422 0 0 0 0 0 0 0),(word 161902148 0 0 0 0 0 0 0),(word 1579399839 0 0 0 0 0 0 0),(word 382117453 0 0 0 0 0 0 0),(word 194087961 0 0 0 0 0 0 0),(word 2032561972 0 0 0 0 0 0 0),(word 776922159 0 0 0 0 0 0 0),(word 1650939370 0 0 0 0 0 0 0),(word 2033519414 0 0 0 0 0 0 0),(word 2136518758 0 0 0 0 0 0 0),(word 1946619697 0 0 0 0 0 0 0),(word 1109767735 0 0 0 0 0 0 0),(word 735305331 0 0 0 0 0 0 0),(word 875405918 0 0 0 0 0 0 0),(word 1043561125 0 0 0 0 0 0 0),(word 179745962 0 0 0 0 0 0 0),(word 1988531071 0 0 0 0 0 0 0),(word 1827937363 14599828 1106479874 1802530252 0 0 0 0),(word 1202723823 47598070 2058938651 2060128003 0 0 0 0),(word 1681937766 429834551 1343361997 798061941 0 0 0 0)]
theorem First01Word2 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨143612,by omega⟩ : Fin 262144) 2)) = First01Slot2 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First01Packed0 First01Packed1 First01Decode0 First01Decode1 2]
  funext l
  fin_cases l <;> rfl
def First01Slot3 : Fin 29 → WideExact := ![(word 503442682 0 0 0 0 0 0 0),(word 1819639025 0 0 0 0 0 0 0),(word 881945594 0 0 0 0 0 0 0),(word 750921080 0 0 0 0 0 0 0),(word 930196498 0 0 0 0 0 0 0),(word 191946232 0 0 0 0 0 0 0),(word 51242007 0 0 0 0 0 0 0),(word 1403176292 0 0 0 0 0 0 0),(word 923666785 0 0 0 0 0 0 0),(word 1305363262 0 0 0 0 0 0 0),(word 1750273840 0 0 0 0 0 0 0),(word 1018444158 0 0 0 0 0 0 0),(word 1439413579 0 0 0 0 0 0 0),(word 1944008585 0 0 0 0 0 0 0),(word 881459362 0 0 0 0 0 0 0),(word 1798910220 0 0 0 0 0 0 0),(word 2093805584 0 0 0 0 0 0 0),(word 1735042656 0 0 0 0 0 0 0),(word 391960346 0 0 0 0 0 0 0),(word 58153393 0 0 0 0 0 0 0),(word 511671518 0 0 0 0 0 0 0),(word 1827472552 0 0 0 0 0 0 0),(word 419287017 0 0 0 0 0 0 0),(word 200845225 0 0 0 0 0 0 0),(word 1982545504 0 0 0 0 0 0 0),(word 292301397 0 0 0 0 0 0 0),(word 385536696 127276270 1515554413 947604003 0 0 0 0),(word 169492380 666750165 1996393069 1162192383 0 0 0 0),(word 1928337120 1094494502 1468207237 1010017811 0 0 0 0)]
theorem First01Word3 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨143612,by omega⟩ : Fin 262144) 3)) = First01Slot3 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First01Packed0 First01Packed1 First01Decode0 First01Decode1 3]
  funext l
  fin_cases l <;> rfl
#print axioms First01Decode0
#print axioms First01Decode1
#print axioms First01Word0
#print axioms First01Word1
#print axioms First01Word2
#print axioms First01Word3
end AspisRefine.PinnedArithmetic
