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
theorem First12Selected0 : selectedPosition pinnedQueries 0 219971 = some 12 := by rfl
theorem First12Packed0 : packed pinnedParsed pinnedQueries 0 219971 = some (slice proofBytes 20039 480) := by
  exact packed_first_selected _ _ 0 219971 12 (by omega) First12Selected0
theorem First12Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 20039 480) = some First12C1 := by
  rw [leaf0_12Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  rfl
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
