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
def First14C1 : MixedLeafEncoding.C1 := ![(![766769640,1539537703,231448878,1965082146,1234368218,1379108539,1677187402,1433358045,1936895081,1350639333,988058474,1381919621,1335353011,408572206,1147832507,1185113185,188177897,1211933374,756601024,1336766301,1998309579,1432244077,1389819571,1974515023,659652163,724955851],⟨⟨253152731,330726297⟩,⟨1439188493,1063255676⟩⟩),(![185610229,1938099589,1310870477,954900662,1830956565,229506737,1157119261,2007865262,1598755170,2112560721,1128435864,17947440,1098469957,607284008,596931269,1653059543,393088469,1250775898,1505341084,1873630526,710966598,344980555,1430304122,157876263,997892756,936643111],⟨⟨921169893,873500101⟩,⟨1782090420,444112690⟩⟩),(![646400693,844731006,1982011199,357255843,1567225870,1835758788,2121000067,518207139,2090283408,1842738905,2040583689,1173422486,127629591,538473353,302997978,1912038115,460695506,2116473407,1628777929,1690879328,770293744,557107484,956120260,747905896,1973616432,955318940],⟨⟨409054939,220474254⟩,⟨1291879999,751219431⟩⟩),(![673822466,1975882221,86342706,1583450020,988303849,2088276313,363663504,1278301890,1452092624,1055927601,2103843757,1095011701,1629442476,1687530735,1515863506,1183353521,202568075,1416269817,1536971079,137979718,783391535,339080009,833728871,1782520021,248644407,632849087],⟨⟨1511565977,1609901445⟩,⟨1717746555,2054666899⟩⟩)]
def First14C2 : MixedLeafEncoding.C2 := ![![⟨⟨63446053,1143056492⟩,⟨80253280,1191020285⟩⟩,⟨⟨1821568540,156604305⟩,⟨455237382,1309963418⟩⟩],![⟨⟨131562802,193700430⟩,⟨1563509017,563140326⟩⟩,⟨⟨1927645836,164988249⟩,⟨848280261,755122961⟩⟩],![⟨⟨1163670079,1506828888⟩,⟨569559494,172032925⟩⟩,⟨⟨331481330,1148859940⟩,⟨718054579,1395347343⟩⟩],![⟨⟨1707823838,1250851960⟩,⟨62528951,950708175⟩⟩,⟨⟨1572340501,2007569991⟩,⟨873191737,1612902440⟩⟩]]
theorem First14Selected0 : selectedPosition pinnedQueries 0 214913 = some 14 := by rfl
theorem First14Packed0 : packed pinnedParsed pinnedQueries 0 214913 = some (slice proofBytes 21703 480) := by
  exact packed_first_selected _ _ 0 214913 14 (by omega) First14Selected0
theorem First14Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 21703 480) = some First14C1 := by
  rw [leaf0_14Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  rfl
theorem First14Selected1 : selectedPosition pinnedQueries 1 214913 = some 14 := by rfl
theorem First14Packed1 : packed pinnedParsed pinnedQueries 1 214913 = some (slice proofBytes 22183 128) := by
  exact packed_first_selected _ _ 1 214913 14 (by omega) First14Selected1
theorem First14Decode1 : MixedLeafDecoder.decodeC2 (slice proofBytes 22183 128) = some First14C2 := by
  rw [leaf1_14Payload]
  apply (MixedLeafDecoder.decodeC2_eq_some_iff _ _).mpr
  rfl
def First14Slot0 : Fin 29 → WideExact := ![(word 766769640 0 0 0 0 0 0 0),(word 1539537703 0 0 0 0 0 0 0),(word 231448878 0 0 0 0 0 0 0),(word 1965082146 0 0 0 0 0 0 0),(word 1234368218 0 0 0 0 0 0 0),(word 1379108539 0 0 0 0 0 0 0),(word 1677187402 0 0 0 0 0 0 0),(word 1433358045 0 0 0 0 0 0 0),(word 1936895081 0 0 0 0 0 0 0),(word 1350639333 0 0 0 0 0 0 0),(word 988058474 0 0 0 0 0 0 0),(word 1381919621 0 0 0 0 0 0 0),(word 1335353011 0 0 0 0 0 0 0),(word 408572206 0 0 0 0 0 0 0),(word 1147832507 0 0 0 0 0 0 0),(word 1185113185 0 0 0 0 0 0 0),(word 188177897 0 0 0 0 0 0 0),(word 1211933374 0 0 0 0 0 0 0),(word 756601024 0 0 0 0 0 0 0),(word 1336766301 0 0 0 0 0 0 0),(word 1998309579 0 0 0 0 0 0 0),(word 1432244077 0 0 0 0 0 0 0),(word 1389819571 0 0 0 0 0 0 0),(word 1974515023 0 0 0 0 0 0 0),(word 659652163 0 0 0 0 0 0 0),(word 724955851 0 0 0 0 0 0 0),(word 63446053 1143056492 80253280 1191020285 0 0 0 0),(word 1821568540 156604305 455237382 1309963418 0 0 0 0),(word 253152731 330726297 1439188493 1063255676 0 0 0 0)]
theorem First14Word0 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨214913,by omega⟩ : Fin 262144) 0)) = First14Slot0 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First14Packed0 First14Packed1 First14Decode0 First14Decode1 0]
  funext l
  fin_cases l <;> rfl
def First14Slot1 : Fin 29 → WideExact := ![(word 185610229 0 0 0 0 0 0 0),(word 1938099589 0 0 0 0 0 0 0),(word 1310870477 0 0 0 0 0 0 0),(word 954900662 0 0 0 0 0 0 0),(word 1830956565 0 0 0 0 0 0 0),(word 229506737 0 0 0 0 0 0 0),(word 1157119261 0 0 0 0 0 0 0),(word 2007865262 0 0 0 0 0 0 0),(word 1598755170 0 0 0 0 0 0 0),(word 2112560721 0 0 0 0 0 0 0),(word 1128435864 0 0 0 0 0 0 0),(word 17947440 0 0 0 0 0 0 0),(word 1098469957 0 0 0 0 0 0 0),(word 607284008 0 0 0 0 0 0 0),(word 596931269 0 0 0 0 0 0 0),(word 1653059543 0 0 0 0 0 0 0),(word 393088469 0 0 0 0 0 0 0),(word 1250775898 0 0 0 0 0 0 0),(word 1505341084 0 0 0 0 0 0 0),(word 1873630526 0 0 0 0 0 0 0),(word 710966598 0 0 0 0 0 0 0),(word 344980555 0 0 0 0 0 0 0),(word 1430304122 0 0 0 0 0 0 0),(word 157876263 0 0 0 0 0 0 0),(word 997892756 0 0 0 0 0 0 0),(word 936643111 0 0 0 0 0 0 0),(word 131562802 193700430 1563509017 563140326 0 0 0 0),(word 1927645836 164988249 848280261 755122961 0 0 0 0),(word 921169893 873500101 1782090420 444112690 0 0 0 0)]
theorem First14Word1 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨214913,by omega⟩ : Fin 262144) 1)) = First14Slot1 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First14Packed0 First14Packed1 First14Decode0 First14Decode1 1]
  funext l
  fin_cases l <;> rfl
def First14Slot2 : Fin 29 → WideExact := ![(word 646400693 0 0 0 0 0 0 0),(word 844731006 0 0 0 0 0 0 0),(word 1982011199 0 0 0 0 0 0 0),(word 357255843 0 0 0 0 0 0 0),(word 1567225870 0 0 0 0 0 0 0),(word 1835758788 0 0 0 0 0 0 0),(word 2121000067 0 0 0 0 0 0 0),(word 518207139 0 0 0 0 0 0 0),(word 2090283408 0 0 0 0 0 0 0),(word 1842738905 0 0 0 0 0 0 0),(word 2040583689 0 0 0 0 0 0 0),(word 1173422486 0 0 0 0 0 0 0),(word 127629591 0 0 0 0 0 0 0),(word 538473353 0 0 0 0 0 0 0),(word 302997978 0 0 0 0 0 0 0),(word 1912038115 0 0 0 0 0 0 0),(word 460695506 0 0 0 0 0 0 0),(word 2116473407 0 0 0 0 0 0 0),(word 1628777929 0 0 0 0 0 0 0),(word 1690879328 0 0 0 0 0 0 0),(word 770293744 0 0 0 0 0 0 0),(word 557107484 0 0 0 0 0 0 0),(word 956120260 0 0 0 0 0 0 0),(word 747905896 0 0 0 0 0 0 0),(word 1973616432 0 0 0 0 0 0 0),(word 955318940 0 0 0 0 0 0 0),(word 1163670079 1506828888 569559494 172032925 0 0 0 0),(word 331481330 1148859940 718054579 1395347343 0 0 0 0),(word 409054939 220474254 1291879999 751219431 0 0 0 0)]
theorem First14Word2 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨214913,by omega⟩ : Fin 262144) 2)) = First14Slot2 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First14Packed0 First14Packed1 First14Decode0 First14Decode1 2]
  funext l
  fin_cases l <;> rfl
def First14Slot3 : Fin 29 → WideExact := ![(word 673822466 0 0 0 0 0 0 0),(word 1975882221 0 0 0 0 0 0 0),(word 86342706 0 0 0 0 0 0 0),(word 1583450020 0 0 0 0 0 0 0),(word 988303849 0 0 0 0 0 0 0),(word 2088276313 0 0 0 0 0 0 0),(word 363663504 0 0 0 0 0 0 0),(word 1278301890 0 0 0 0 0 0 0),(word 1452092624 0 0 0 0 0 0 0),(word 1055927601 0 0 0 0 0 0 0),(word 2103843757 0 0 0 0 0 0 0),(word 1095011701 0 0 0 0 0 0 0),(word 1629442476 0 0 0 0 0 0 0),(word 1687530735 0 0 0 0 0 0 0),(word 1515863506 0 0 0 0 0 0 0),(word 1183353521 0 0 0 0 0 0 0),(word 202568075 0 0 0 0 0 0 0),(word 1416269817 0 0 0 0 0 0 0),(word 1536971079 0 0 0 0 0 0 0),(word 137979718 0 0 0 0 0 0 0),(word 783391535 0 0 0 0 0 0 0),(word 339080009 0 0 0 0 0 0 0),(word 833728871 0 0 0 0 0 0 0),(word 1782520021 0 0 0 0 0 0 0),(word 248644407 0 0 0 0 0 0 0),(word 632849087 0 0 0 0 0 0 0),(word 1707823838 1250851960 62528951 950708175 0 0 0 0),(word 1572340501 2007569991 873191737 1612902440 0 0 0 0),(word 1511565977 1609901445 1717746555 2054666899 0 0 0 0)]
theorem First14Word3 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨214913,by omega⟩ : Fin 262144) 3)) = First14Slot3 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First14Packed0 First14Packed1 First14Decode0 First14Decode1 3]
  funext l
  fin_cases l <;> rfl
#print axioms First14Decode0
#print axioms First14Decode1
#print axioms First14Word0
#print axioms First14Word1
#print axioms First14Word2
#print axioms First14Word3
end AspisRefine.PinnedArithmetic
