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
def First03C1 : MixedLeafEncoding.C1 := ![(![1154089326,1894705351,363970006,1884076949,1193015304,1973833653,1831198308,148834519,1509303836,773758265,303168956,890251005,1826033196,1834717372,933545038,317259902,411444896,1279700315,1173756253,2082646343,71112613,958670552,478029705,1354379152,738068068,952489186],⟨⟨1247243048,722244880⟩,⟨1764242391,683325940⟩⟩),(![1670365361,1143105067,756967886,376303014,1491943168,1770513597,1754612444,194065133,1482263684,1923173262,1768722213,116705199,1879758236,1795311800,670561434,1879160866,22412266,205514914,714326219,250581197,424985385,1095595796,838768012,86260422,1296282259,445088367],⟨⟨2062439985,2101159045⟩,⟨399280971,2059409907⟩⟩),(![1999641599,1580063602,1522197230,828127838,371767664,879974884,953225446,1986493826,549190989,756947465,1132579836,1433509760,685607654,1565276835,1648617238,739398366,647702498,1482037267,700027338,106960991,1405543468,1432205013,1276490150,1815993087,1796564943,1850280561],⟨⟨2145589463,1888965991⟩,⟨1101181229,1900724085⟩⟩),(![1764395299,1447453990,1076759241,1483488762,1291423646,400993640,2094321680,332668718,926249923,2001117741,848787952,608030150,72816783,543087964,1521163407,573147155,991523754,1171972430,656672971,1283994366,1886913395,455425441,1217567695,1338954941,2061188332,1710738076],⟨⟨306491134,1503769605⟩,⟨192076327,1351555324⟩⟩)]
def First03C2 : MixedLeafEncoding.C2 := ![![⟨⟨263158958,1261294584⟩,⟨1117107576,1081601346⟩⟩,⟨⟨304725155,306422044⟩,⟨11030088,912015367⟩⟩],![⟨⟨439485074,1216486166⟩,⟨545920988,2130553832⟩⟩,⟨⟨344339513,1972355954⟩,⟨653749447,79855231⟩⟩],![⟨⟨1699161832,2128729857⟩,⟨1069409232,1114131511⟩⟩,⟨⟨1531714375,1973647976⟩,⟨1570052412,538459207⟩⟩],![⟨⟨1496851466,577591794⟩,⟨1608622039,1261554949⟩⟩,⟨⟨2039960141,117215001⟩,⟨1990840805,157555439⟩⟩]]
theorem First03EncodeSlot0 : MixedLeafEncoding.encodeC1Slot (First03C1 0) = octets [110,1,202,68,199,232,238,112,214,189,177,21,149,187,76,112,8,248,27,71,181,79,166,117,100,222,37,109,215,8,223,8,28,38,246,89,57,157,30,46,188,253,17,18,253,38,16,53,44,14,215,108,188,144,91,109,78,196,164,55,126,0,233,18,160,38,134,24,91,173,70,76,93,25,246,69,71,169,34,124,165,23,61,4,216,38,36,57,137,39,126,28,144,47,186,80,100,6,254,43,226,212,197,56,40,107,87,74,16,149,12,43,215,51,40,105,244,185,186,40] := by rfl
theorem First03EncodeSlot1 : MixedLeafEncoding.encodeC1Slot (First03C1 1) = octets [177,192,143,99,43,102,34,68,206,105,30,45,166,237,109,22,0,63,237,88,189,228,135,105,220,66,149,104,237,50,145,11,132,140,89,88,142,75,161,114,37,143,108,105,175,199,244,6,156,213,10,112,184,72,2,107,154,244,247,39,34,184,1,112,234,251,85,1,162,232,63,12,203,192,147,42,205,144,239,14,41,195,84,25,20,119,77,65,140,149,254,49,198,58,36,5,147,178,67,77,111,130,135,26,49,86,238,122,133,36,61,125,75,139,204,23,243,25,192,122] := by rfl
theorem First03EncodeSlot2 : MixedLeafEncoding.encodeC1Slot (First03C1 2) = octets [255,27,48,119,114,219,45,94,238,226,186,90,94,58,92,49,112,185,40,22,228,89,115,52,230,16,209,56,130,125,103,118,77,253,187,32,9,26,30,45,252,203,129,67,128,159,113,85,230,138,221,40,163,58,76,93,22,231,67,98,222,82,18,44,226,39,155,38,19,24,86,88,202,145,185,41,95,24,96,6,44,228,198,83,213,182,93,85,166,177,21,76,255,218,61,108,207,103,21,107,113,10,73,110,215,24,227,127,103,85,151,112,45,177,162,65,117,191,74,113] := by rfl
theorem First03EncodeSlot3 : MixedLeafEncoding.encodeC1Slot (First03C1 3) = octets [35,137,42,105,38,101,70,86,201,10,46,64,250,61,108,88,158,143,249,76,104,173,230,23,16,208,212,124,46,31,212,19,195,115,53,55,45,162,70,119,240,121,151,50,198,205,61,36,143,24,87,4,92,221,94,32,143,28,171,90,19,136,41,34,170,115,25,59,78,225,218,69,203,8,36,39,254,50,136,76,115,3,120,112,161,61,37,27,207,155,146,72,189,212,206,79,236,60,219,122,156,202,247,101,254,174,68,18,5,180,161,89,39,218,114,11,252,24,143,80] := by rfl
theorem First03Selected0 : selectedPosition pinnedQueries 0 39570 = some 3 := by rfl
theorem First03Packed0 : packed pinnedParsed pinnedQueries 0 39570 = some (slice proofBytes 12551 480) := by
  exact packed_first_selected _ _ 0 39570 3 (by omega) First03Selected0
theorem First03Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 12551 480) = some First03C1 := by
  rw [leaf0_3Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  change MixedLeafEncoding.encodeC1Slot (First03C1 0) ++ (MixedLeafEncoding.encodeC1Slot (First03C1 1) ++ (MixedLeafEncoding.encodeC1Slot (First03C1 2) ++ (MixedLeafEncoding.encodeC1Slot (First03C1 3) ++ []))) = _
  rw [First03EncodeSlot0,First03EncodeSlot1,First03EncodeSlot2,First03EncodeSlot3]
  apply eq_from_slices 8 64 _ _ (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega) (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega)
  intro k hk
  interval_cases k
  all_goals simp only [slice,List.drop_append,List.take_append,take_octets,drop_octets,nil_octets,octets_length,List.length_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.drop_nil,List.take_succ_cons,List.take_zero,List.take_nil,List.nil_append,List.append_nil,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul] <;> rfl
theorem First03Selected1 : selectedPosition pinnedQueries 1 39570 = some 3 := by rfl
theorem First03Packed1 : packed pinnedParsed pinnedQueries 1 39570 = some (slice proofBytes 13031 128) := by
  exact packed_first_selected _ _ 1 39570 3 (by omega) First03Selected1
theorem First03Decode1 : MixedLeafDecoder.decodeC2 (slice proofBytes 13031 128) = some First03C2 := by
  rw [leaf1_3Payload]
  apply (MixedLeafDecoder.decodeC2_eq_some_iff _ _).mpr
  rfl
def First03Slot0 : Fin 29 → WideExact := ![(word 1154089326 0 0 0 0 0 0 0),(word 1894705351 0 0 0 0 0 0 0),(word 363970006 0 0 0 0 0 0 0),(word 1884076949 0 0 0 0 0 0 0),(word 1193015304 0 0 0 0 0 0 0),(word 1973833653 0 0 0 0 0 0 0),(word 1831198308 0 0 0 0 0 0 0),(word 148834519 0 0 0 0 0 0 0),(word 1509303836 0 0 0 0 0 0 0),(word 773758265 0 0 0 0 0 0 0),(word 303168956 0 0 0 0 0 0 0),(word 890251005 0 0 0 0 0 0 0),(word 1826033196 0 0 0 0 0 0 0),(word 1834717372 0 0 0 0 0 0 0),(word 933545038 0 0 0 0 0 0 0),(word 317259902 0 0 0 0 0 0 0),(word 411444896 0 0 0 0 0 0 0),(word 1279700315 0 0 0 0 0 0 0),(word 1173756253 0 0 0 0 0 0 0),(word 2082646343 0 0 0 0 0 0 0),(word 71112613 0 0 0 0 0 0 0),(word 958670552 0 0 0 0 0 0 0),(word 478029705 0 0 0 0 0 0 0),(word 1354379152 0 0 0 0 0 0 0),(word 738068068 0 0 0 0 0 0 0),(word 952489186 0 0 0 0 0 0 0),(word 263158958 1261294584 1117107576 1081601346 0 0 0 0),(word 304725155 306422044 11030088 912015367 0 0 0 0),(word 1247243048 722244880 1764242391 683325940 0 0 0 0)]
theorem First03Word0 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨39570,by omega⟩ : Fin 262144) 0)) = First03Slot0 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First03Packed0 First03Packed1 First03Decode0 First03Decode1 0]
  funext l
  fin_cases l <;> rfl
def First03Slot1 : Fin 29 → WideExact := ![(word 1670365361 0 0 0 0 0 0 0),(word 1143105067 0 0 0 0 0 0 0),(word 756967886 0 0 0 0 0 0 0),(word 376303014 0 0 0 0 0 0 0),(word 1491943168 0 0 0 0 0 0 0),(word 1770513597 0 0 0 0 0 0 0),(word 1754612444 0 0 0 0 0 0 0),(word 194065133 0 0 0 0 0 0 0),(word 1482263684 0 0 0 0 0 0 0),(word 1923173262 0 0 0 0 0 0 0),(word 1768722213 0 0 0 0 0 0 0),(word 116705199 0 0 0 0 0 0 0),(word 1879758236 0 0 0 0 0 0 0),(word 1795311800 0 0 0 0 0 0 0),(word 670561434 0 0 0 0 0 0 0),(word 1879160866 0 0 0 0 0 0 0),(word 22412266 0 0 0 0 0 0 0),(word 205514914 0 0 0 0 0 0 0),(word 714326219 0 0 0 0 0 0 0),(word 250581197 0 0 0 0 0 0 0),(word 424985385 0 0 0 0 0 0 0),(word 1095595796 0 0 0 0 0 0 0),(word 838768012 0 0 0 0 0 0 0),(word 86260422 0 0 0 0 0 0 0),(word 1296282259 0 0 0 0 0 0 0),(word 445088367 0 0 0 0 0 0 0),(word 439485074 1216486166 545920988 2130553832 0 0 0 0),(word 344339513 1972355954 653749447 79855231 0 0 0 0),(word 2062439985 2101159045 399280971 2059409907 0 0 0 0)]
theorem First03Word1 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨39570,by omega⟩ : Fin 262144) 1)) = First03Slot1 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First03Packed0 First03Packed1 First03Decode0 First03Decode1 1]
  funext l
  fin_cases l <;> rfl
def First03Slot2 : Fin 29 → WideExact := ![(word 1999641599 0 0 0 0 0 0 0),(word 1580063602 0 0 0 0 0 0 0),(word 1522197230 0 0 0 0 0 0 0),(word 828127838 0 0 0 0 0 0 0),(word 371767664 0 0 0 0 0 0 0),(word 879974884 0 0 0 0 0 0 0),(word 953225446 0 0 0 0 0 0 0),(word 1986493826 0 0 0 0 0 0 0),(word 549190989 0 0 0 0 0 0 0),(word 756947465 0 0 0 0 0 0 0),(word 1132579836 0 0 0 0 0 0 0),(word 1433509760 0 0 0 0 0 0 0),(word 685607654 0 0 0 0 0 0 0),(word 1565276835 0 0 0 0 0 0 0),(word 1648617238 0 0 0 0 0 0 0),(word 739398366 0 0 0 0 0 0 0),(word 647702498 0 0 0 0 0 0 0),(word 1482037267 0 0 0 0 0 0 0),(word 700027338 0 0 0 0 0 0 0),(word 106960991 0 0 0 0 0 0 0),(word 1405543468 0 0 0 0 0 0 0),(word 1432205013 0 0 0 0 0 0 0),(word 1276490150 0 0 0 0 0 0 0),(word 1815993087 0 0 0 0 0 0 0),(word 1796564943 0 0 0 0 0 0 0),(word 1850280561 0 0 0 0 0 0 0),(word 1699161832 2128729857 1069409232 1114131511 0 0 0 0),(word 1531714375 1973647976 1570052412 538459207 0 0 0 0),(word 2145589463 1888965991 1101181229 1900724085 0 0 0 0)]
theorem First03Word2 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨39570,by omega⟩ : Fin 262144) 2)) = First03Slot2 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First03Packed0 First03Packed1 First03Decode0 First03Decode1 2]
  funext l
  fin_cases l <;> rfl
def First03Slot3 : Fin 29 → WideExact := ![(word 1764395299 0 0 0 0 0 0 0),(word 1447453990 0 0 0 0 0 0 0),(word 1076759241 0 0 0 0 0 0 0),(word 1483488762 0 0 0 0 0 0 0),(word 1291423646 0 0 0 0 0 0 0),(word 400993640 0 0 0 0 0 0 0),(word 2094321680 0 0 0 0 0 0 0),(word 332668718 0 0 0 0 0 0 0),(word 926249923 0 0 0 0 0 0 0),(word 2001117741 0 0 0 0 0 0 0),(word 848787952 0 0 0 0 0 0 0),(word 608030150 0 0 0 0 0 0 0),(word 72816783 0 0 0 0 0 0 0),(word 543087964 0 0 0 0 0 0 0),(word 1521163407 0 0 0 0 0 0 0),(word 573147155 0 0 0 0 0 0 0),(word 991523754 0 0 0 0 0 0 0),(word 1171972430 0 0 0 0 0 0 0),(word 656672971 0 0 0 0 0 0 0),(word 1283994366 0 0 0 0 0 0 0),(word 1886913395 0 0 0 0 0 0 0),(word 455425441 0 0 0 0 0 0 0),(word 1217567695 0 0 0 0 0 0 0),(word 1338954941 0 0 0 0 0 0 0),(word 2061188332 0 0 0 0 0 0 0),(word 1710738076 0 0 0 0 0 0 0),(word 1496851466 577591794 1608622039 1261554949 0 0 0 0),(word 2039960141 117215001 1990840805 157555439 0 0 0 0),(word 306491134 1503769605 192076327 1351555324 0 0 0 0)]
theorem First03Word3 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨39570,by omega⟩ : Fin 262144) 3)) = First03Slot3 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First03Packed0 First03Packed1 First03Decode0 First03Decode1 3]
  funext l
  fin_cases l <;> rfl
#print axioms First03Decode0
#print axioms First03Decode1
#print axioms First03Word0
#print axioms First03Word1
#print axioms First03Word2
#print axioms First03Word3
end AspisRefine.PinnedArithmetic
