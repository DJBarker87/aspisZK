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
def First12C1 : MixedLeafEncoding.C1 := ![(![1386061579,370423863,903185462,1211432201,420326776,1637671951,829568726,1873320770,952283932,1426278197,1528450810,59224464,547311475,261660772,451374462,579357422,1287986030,1028805112,858273036,1182686194,81614637,1946024194,826806051,215523933,1076726607,1483991631],⟨⟨292616747,1340653895⟩,⟨1611931756,1610335832⟩⟩),(![23705927,193973120,1159371059,2069489814,1615857347,1522033319,1647652634,340377044,168274615,1805323248,2010247659,795859493,1242919195,2066218023,1190762682,1790595889,919939271,399875305,1506996411,341594017,253912574,1083577124,1326774635,1240548126,1708093572,709093126],⟨⟨1900684609,1821233152⟩,⟨1185012972,1157560056⟩⟩),(![1203785530,969591230,1900905646,1327704829,1740613636,685319327,1594241963,672428368,1189304664,1459234441,489003210,1815295054,297157597,1327060345,485298558,933870357,541605503,132593185,1203018214,1466199081,1033222491,1171235902,150105802,229474607,260462056,115653151],⟨⟨1252463905,1542442534⟩,⟨2037722374,820799119⟩⟩),(![1759685250,1679569388,436541436,1152615796,163723511,208799104,1712619850,826944996,771373610,1345743802,971560750,276639279,1484936961,1049063817,1342566738,1019032144,1194548225,1112125314,1569555204,191578330,2022182994,985541110,342892654,782954243,592755826,1928155348],⟨⟨654007110,941569692⟩,⟨1466912427,1445557885⟩⟩)]
def First12C2 : MixedLeafEncoding.C2 := ![![⟨⟨1367833576,174108200⟩,⟨1329805809,823514204⟩⟩,⟨⟨1255480136,1062937626⟩,⟨1158335193,1251203366⟩⟩],![⟨⟨1961043165,597277152⟩,⟨1901199902,1995440982⟩⟩,⟨⟨1090938978,1460864010⟩,⟨386347362,63844313⟩⟩],![⟨⟨1584820452,274950923⟩,⟨1363230640,599207491⟩⟩,⟨⟨696654614,1368528179⟩,⟨1446252041,1292641298⟩⟩],![⟨⟨2131231418,2108470507⟩,⟨1546185005,721485433⟩⟩,⟨⟨1302976455,2002773664⟩,⟨1306479009,1972379587⟩⟩]]
theorem First12EncodeSlot0 : MixedLeafEncoding.encodeC1Slot (First12C1 0) = octets [11,159,157,82,55,56,20,22,54,132,213,53,9,253,52,72,120,173,13,25,15,228,156,97,214,54,114,49,66,155,168,111,28,179,194,56,53,71,3,85,250,78,26,91,144,177,135,3,115,79,159,32,100,160,152,15,126,109,231,26,238,74,136,34,110,27,197,76,248,81,82,61,12,53,40,51,242,91,126,70,45,87,221,4,2,249,253,115,35,15,72,49,93,162,216,12,79,139,45,64,79,234,115,88,43,250,112,17,71,193,232,79,108,32,20,96,88,198,251,95] := by rfl
theorem First12EncodeSlot1 : MixedLeafEncoding.encodeC1Slot (First12C1 1) = octets [71,185,105,1,128,203,143,11,51,153,26,69,150,232,89,123,195,6,80,96,167,98,184,90,26,47,53,98,212,189,73,20,183,170,7,10,240,11,155,107,235,241,209,119,37,218,111,47,27,113,21,74,39,252,39,123,186,152,249,70,49,83,186,106,199,40,213,54,233,156,213,23,187,240,210,89,161,79,92,20,254,101,34,15,36,19,150,64,107,249,20,79,30,67,241,73,132,112,207,101,6,231,67,42,65,37,74,113,0,208,141,108,236,220,161,70,248,246,254,68] := by rfl
theorem First12EncodeSlot2 : MixedLeafEncoding.encodeC1Slot (First12C1 2) = octets [58,79,192,71,190,201,202,57,174,132,77,113,253,42,35,79,4,168,191,103,159,36,217,40,171,51,6,95,80,113,20,40,88,89,227,70,137,38,250,86,202,152,37,29,78,52,51,108,221,67,182,17,121,85,25,79,126,17,237,28,21,187,169,55,127,62,72,32,33,54,231,7,230,153,180,71,41,108,100,87,91,185,149,61,62,164,207,69,202,110,242,8,47,129,173,13,232,85,134,15,31,186,228,6,33,21,167,74,38,206,239,91,6,45,117,121,143,102,236,48] := by rfl
theorem First12EncodeSlot3 : MixedLeafEncoding.encodeC1Slot (First12C1 3) = octets [130,170,226,104,236,49,28,100,252,23,5,26,116,133,179,68,247,56,194,9,128,5,114,12,74,129,20,102,228,45,74,49,42,58,250,45,186,107,54,80,46,215,232,57,47,46,125,16,1,87,130,88,137,113,135,62,82,241,5,80,80,50,189,60,1,92,51,71,130,175,73,66,4,131,141,93,218,64,107,11,82,16,136,120,246,41,190,58,110,32,112,20,3,239,170,46,114,188,84,35,212,80,237,114,70,91,251,38,156,54,31,56,171,78,111,87,125,118,41,86] := by rfl
theorem First12Selected0 : selectedPosition pinnedQueries 0 219971 = some 12 := by rfl
theorem First12Packed0 : packed pinnedParsed pinnedQueries 0 219971 = some (slice proofBytes 20039 480) := by
  exact packed_first_selected _ _ 0 219971 12 (by omega) First12Selected0
theorem First12Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 20039 480) = some First12C1 := by
  rw [leaf0_12Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  change MixedLeafEncoding.encodeC1Slot (First12C1 0) ++ (MixedLeafEncoding.encodeC1Slot (First12C1 1) ++ (MixedLeafEncoding.encodeC1Slot (First12C1 2) ++ (MixedLeafEncoding.encodeC1Slot (First12C1 3) ++ []))) = _
  rw [First12EncodeSlot0,First12EncodeSlot1,First12EncodeSlot2,First12EncodeSlot3]
  apply eq_from_slices 8 64 _ _ (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega) (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega)
  intro k hk
  interval_cases k
  all_goals simp only [slice,List.drop_append,List.take_append,take_octets,drop_octets,nil_octets,octets_length,List.length_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.drop_nil,List.take_succ_cons,List.take_zero,List.take_nil,List.nil_append,List.append_nil,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul] <;> rfl
theorem First12Selected1 : selectedPosition pinnedQueries 1 219971 = some 12 := by rfl
theorem First12Packed1 : packed pinnedParsed pinnedQueries 1 219971 = some (slice proofBytes 20519 128) := by
  exact packed_first_selected _ _ 1 219971 12 (by omega) First12Selected1
theorem First12Decode1 : MixedLeafDecoder.decodeC2 (slice proofBytes 20519 128) = some First12C2 := by
  rw [leaf1_12Payload]
  apply (MixedLeafDecoder.decodeC2_eq_some_iff _ _).mpr
  rfl
def First12Slot0 : Fin 29 → WideExact := ![(word 1386061579 0 0 0 0 0 0 0),(word 370423863 0 0 0 0 0 0 0),(word 903185462 0 0 0 0 0 0 0),(word 1211432201 0 0 0 0 0 0 0),(word 420326776 0 0 0 0 0 0 0),(word 1637671951 0 0 0 0 0 0 0),(word 829568726 0 0 0 0 0 0 0),(word 1873320770 0 0 0 0 0 0 0),(word 952283932 0 0 0 0 0 0 0),(word 1426278197 0 0 0 0 0 0 0),(word 1528450810 0 0 0 0 0 0 0),(word 59224464 0 0 0 0 0 0 0),(word 547311475 0 0 0 0 0 0 0),(word 261660772 0 0 0 0 0 0 0),(word 451374462 0 0 0 0 0 0 0),(word 579357422 0 0 0 0 0 0 0),(word 1287986030 0 0 0 0 0 0 0),(word 1028805112 0 0 0 0 0 0 0),(word 858273036 0 0 0 0 0 0 0),(word 1182686194 0 0 0 0 0 0 0),(word 81614637 0 0 0 0 0 0 0),(word 1946024194 0 0 0 0 0 0 0),(word 826806051 0 0 0 0 0 0 0),(word 215523933 0 0 0 0 0 0 0),(word 1076726607 0 0 0 0 0 0 0),(word 1483991631 0 0 0 0 0 0 0),(word 1367833576 174108200 1329805809 823514204 0 0 0 0),(word 1255480136 1062937626 1158335193 1251203366 0 0 0 0),(word 292616747 1340653895 1611931756 1610335832 0 0 0 0)]
theorem First12Word0 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨219971,by omega⟩ : Fin 262144) 0)) = First12Slot0 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First12Packed0 First12Packed1 First12Decode0 First12Decode1 0]
  funext l
  fin_cases l <;> rfl
def First12Slot1 : Fin 29 → WideExact := ![(word 23705927 0 0 0 0 0 0 0),(word 193973120 0 0 0 0 0 0 0),(word 1159371059 0 0 0 0 0 0 0),(word 2069489814 0 0 0 0 0 0 0),(word 1615857347 0 0 0 0 0 0 0),(word 1522033319 0 0 0 0 0 0 0),(word 1647652634 0 0 0 0 0 0 0),(word 340377044 0 0 0 0 0 0 0),(word 168274615 0 0 0 0 0 0 0),(word 1805323248 0 0 0 0 0 0 0),(word 2010247659 0 0 0 0 0 0 0),(word 795859493 0 0 0 0 0 0 0),(word 1242919195 0 0 0 0 0 0 0),(word 2066218023 0 0 0 0 0 0 0),(word 1190762682 0 0 0 0 0 0 0),(word 1790595889 0 0 0 0 0 0 0),(word 919939271 0 0 0 0 0 0 0),(word 399875305 0 0 0 0 0 0 0),(word 1506996411 0 0 0 0 0 0 0),(word 341594017 0 0 0 0 0 0 0),(word 253912574 0 0 0 0 0 0 0),(word 1083577124 0 0 0 0 0 0 0),(word 1326774635 0 0 0 0 0 0 0),(word 1240548126 0 0 0 0 0 0 0),(word 1708093572 0 0 0 0 0 0 0),(word 709093126 0 0 0 0 0 0 0),(word 1961043165 597277152 1901199902 1995440982 0 0 0 0),(word 1090938978 1460864010 386347362 63844313 0 0 0 0),(word 1900684609 1821233152 1185012972 1157560056 0 0 0 0)]
theorem First12Word1 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨219971,by omega⟩ : Fin 262144) 1)) = First12Slot1 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First12Packed0 First12Packed1 First12Decode0 First12Decode1 1]
  funext l
  fin_cases l <;> rfl
def First12Slot2 : Fin 29 → WideExact := ![(word 1203785530 0 0 0 0 0 0 0),(word 969591230 0 0 0 0 0 0 0),(word 1900905646 0 0 0 0 0 0 0),(word 1327704829 0 0 0 0 0 0 0),(word 1740613636 0 0 0 0 0 0 0),(word 685319327 0 0 0 0 0 0 0),(word 1594241963 0 0 0 0 0 0 0),(word 672428368 0 0 0 0 0 0 0),(word 1189304664 0 0 0 0 0 0 0),(word 1459234441 0 0 0 0 0 0 0),(word 489003210 0 0 0 0 0 0 0),(word 1815295054 0 0 0 0 0 0 0),(word 297157597 0 0 0 0 0 0 0),(word 1327060345 0 0 0 0 0 0 0),(word 485298558 0 0 0 0 0 0 0),(word 933870357 0 0 0 0 0 0 0),(word 541605503 0 0 0 0 0 0 0),(word 132593185 0 0 0 0 0 0 0),(word 1203018214 0 0 0 0 0 0 0),(word 1466199081 0 0 0 0 0 0 0),(word 1033222491 0 0 0 0 0 0 0),(word 1171235902 0 0 0 0 0 0 0),(word 150105802 0 0 0 0 0 0 0),(word 229474607 0 0 0 0 0 0 0),(word 260462056 0 0 0 0 0 0 0),(word 115653151 0 0 0 0 0 0 0),(word 1584820452 274950923 1363230640 599207491 0 0 0 0),(word 696654614 1368528179 1446252041 1292641298 0 0 0 0),(word 1252463905 1542442534 2037722374 820799119 0 0 0 0)]
theorem First12Word2 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨219971,by omega⟩ : Fin 262144) 2)) = First12Slot2 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First12Packed0 First12Packed1 First12Decode0 First12Decode1 2]
  funext l
  fin_cases l <;> rfl
def First12Slot3 : Fin 29 → WideExact := ![(word 1759685250 0 0 0 0 0 0 0),(word 1679569388 0 0 0 0 0 0 0),(word 436541436 0 0 0 0 0 0 0),(word 1152615796 0 0 0 0 0 0 0),(word 163723511 0 0 0 0 0 0 0),(word 208799104 0 0 0 0 0 0 0),(word 1712619850 0 0 0 0 0 0 0),(word 826944996 0 0 0 0 0 0 0),(word 771373610 0 0 0 0 0 0 0),(word 1345743802 0 0 0 0 0 0 0),(word 971560750 0 0 0 0 0 0 0),(word 276639279 0 0 0 0 0 0 0),(word 1484936961 0 0 0 0 0 0 0),(word 1049063817 0 0 0 0 0 0 0),(word 1342566738 0 0 0 0 0 0 0),(word 1019032144 0 0 0 0 0 0 0),(word 1194548225 0 0 0 0 0 0 0),(word 1112125314 0 0 0 0 0 0 0),(word 1569555204 0 0 0 0 0 0 0),(word 191578330 0 0 0 0 0 0 0),(word 2022182994 0 0 0 0 0 0 0),(word 985541110 0 0 0 0 0 0 0),(word 342892654 0 0 0 0 0 0 0),(word 782954243 0 0 0 0 0 0 0),(word 592755826 0 0 0 0 0 0 0),(word 1928155348 0 0 0 0 0 0 0),(word 2131231418 2108470507 1546185005 721485433 0 0 0 0),(word 1302976455 2002773664 1306479009 1972379587 0 0 0 0),(word 654007110 941569692 1466912427 1445557885 0 0 0 0)]
theorem First12Word3 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨219971,by omega⟩ : Fin 262144) 3)) = First12Slot3 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First12Packed0 First12Packed1 First12Decode0 First12Decode1 3]
  funext l
  fin_cases l <;> rfl
#print axioms First12Decode0
#print axioms First12Decode1
#print axioms First12Word0
#print axioms First12Word1
#print axioms First12Word2
#print axioms First12Word3
end AspisRefine.PinnedArithmetic
