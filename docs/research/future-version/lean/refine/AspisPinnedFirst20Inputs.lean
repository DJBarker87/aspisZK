import AspisPinnedTree0LeafGroup01
import AspisPinnedTree1LeafGroup01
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
def First20C1 : MixedLeafEncoding.C1 := ![(![353841331,1137146335,77861233,1681068372,1488799957,1381464848,1229446076,1758075203,1983278018,714362001,1982423339,219663633,1531754930,1424559409,630926815,504872945,1600741425,833901077,441095542,1976125603,1148307567,1722059709,654350388,1540592033,1272702646,177295514],⟨⟨408709350,54478200⟩,⟨1799758917,1550251324⟩⟩),(![1228789446,534701151,1035337475,1529798725,1355801220,41581486,97414014,580728068,1829249574,110750103,226082487,678172555,32300955,1701979119,1172422925,630312714,402179090,1850930168,422722241,584684470,439943088,120101042,2122788582,1554419663,1053014023,416221675],⟨⟨2122279915,2032211543⟩,⟨974554862,725133972⟩⟩),(![720475959,881623164,775471745,601322536,177775942,1711665587,1375441282,188861962,823421956,1526084850,713726595,1016478435,846167599,24778841,1043094103,240923131,461914291,362290835,1895979030,1116815168,191395318,1084476848,1383096867,1396538791,860877907,984039413],⟨⟨4852534,1261885705⟩,⟨550436518,868325076⟩⟩),(![1587595741,526559762,1914556780,1344008108,1466342772,293671584,2041137592,660363807,1998301092,1154762905,465278189,769611854,2009940262,1001993307,2130552549,1948703858,1252836956,1441874025,1318422628,241225508,51898351,443605945,1170522090,954847125,929065735,1469544933],⟨⟨1014757821,1610837739⟩,⟨650432974,1481165409⟩⟩)]
def First20C2 : MixedLeafEncoding.C2 := ![![⟨⟨1031261780,1636338174⟩,⟨1708110411,372773884⟩⟩,⟨⟨1183994131,697666640⟩,⟨1016451066,770720931⟩⟩],![⟨⟨825955677,1065429324⟩,⟨1168630567,1380513662⟩⟩,⟨⟨1775758589,1532043197⟩,⟨417518524,1193973684⟩⟩],![⟨⟨1604080280,614714763⟩,⟨1594068083,1400940443⟩⟩,⟨⟨444867110,2049251909⟩,⟨1877871082,898092741⟩⟩],![⟨⟨1710894483,712763853⟩,⟨1782078699,2050565630⟩⟩,⟨⟨1812764691,126300710⟩,⟨1011991439,1581155754⟩⟩]]
theorem First20Selected0 : selectedPosition pinnedQueries 0 71479 = some 20 := by rfl
theorem First20Packed0 : packed pinnedParsed pinnedQueries 0 71479 = some (slice proofBytes 26695 480) := by
  exact packed_first_selected _ _ 0 71479 20 (by omega) First20Selected0
theorem First20Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 26695 480) = some First20C1 := by
  rw [leaf0_20Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  rfl
theorem First20Selected1 : selectedPosition pinnedQueries 1 71479 = some 20 := by rfl
theorem First20Packed1 : packed pinnedParsed pinnedQueries 1 71479 = some (slice proofBytes 27175 128) := by
  exact packed_first_selected _ _ 1 71479 20 (by omega) First20Selected1
theorem First20Decode1 : MixedLeafDecoder.decodeC2 (slice proofBytes 27175 128) = some First20C2 := by
  rw [leaf1_20Payload]
  apply (MixedLeafDecoder.decodeC2_eq_some_iff _ _).mpr
  rfl
def First20Slot0 : Fin 29 → WideExact := ![(word 353841331 0 0 0 0 0 0 0),(word 1137146335 0 0 0 0 0 0 0),(word 77861233 0 0 0 0 0 0 0),(word 1681068372 0 0 0 0 0 0 0),(word 1488799957 0 0 0 0 0 0 0),(word 1381464848 0 0 0 0 0 0 0),(word 1229446076 0 0 0 0 0 0 0),(word 1758075203 0 0 0 0 0 0 0),(word 1983278018 0 0 0 0 0 0 0),(word 714362001 0 0 0 0 0 0 0),(word 1982423339 0 0 0 0 0 0 0),(word 219663633 0 0 0 0 0 0 0),(word 1531754930 0 0 0 0 0 0 0),(word 1424559409 0 0 0 0 0 0 0),(word 630926815 0 0 0 0 0 0 0),(word 504872945 0 0 0 0 0 0 0),(word 1600741425 0 0 0 0 0 0 0),(word 833901077 0 0 0 0 0 0 0),(word 441095542 0 0 0 0 0 0 0),(word 1976125603 0 0 0 0 0 0 0),(word 1148307567 0 0 0 0 0 0 0),(word 1722059709 0 0 0 0 0 0 0),(word 654350388 0 0 0 0 0 0 0),(word 1540592033 0 0 0 0 0 0 0),(word 1272702646 0 0 0 0 0 0 0),(word 177295514 0 0 0 0 0 0 0),(word 1031261780 1636338174 1708110411 372773884 0 0 0 0),(word 1183994131 697666640 1016451066 770720931 0 0 0 0),(word 408709350 54478200 1799758917 1550251324 0 0 0 0)]
theorem First20Word0 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨71479,by omega⟩ : Fin 262144) 0)) = First20Slot0 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First20Packed0 First20Packed1 First20Decode0 First20Decode1 0]
  funext l
  fin_cases l <;> rfl
def First20Slot1 : Fin 29 → WideExact := ![(word 1228789446 0 0 0 0 0 0 0),(word 534701151 0 0 0 0 0 0 0),(word 1035337475 0 0 0 0 0 0 0),(word 1529798725 0 0 0 0 0 0 0),(word 1355801220 0 0 0 0 0 0 0),(word 41581486 0 0 0 0 0 0 0),(word 97414014 0 0 0 0 0 0 0),(word 580728068 0 0 0 0 0 0 0),(word 1829249574 0 0 0 0 0 0 0),(word 110750103 0 0 0 0 0 0 0),(word 226082487 0 0 0 0 0 0 0),(word 678172555 0 0 0 0 0 0 0),(word 32300955 0 0 0 0 0 0 0),(word 1701979119 0 0 0 0 0 0 0),(word 1172422925 0 0 0 0 0 0 0),(word 630312714 0 0 0 0 0 0 0),(word 402179090 0 0 0 0 0 0 0),(word 1850930168 0 0 0 0 0 0 0),(word 422722241 0 0 0 0 0 0 0),(word 584684470 0 0 0 0 0 0 0),(word 439943088 0 0 0 0 0 0 0),(word 120101042 0 0 0 0 0 0 0),(word 2122788582 0 0 0 0 0 0 0),(word 1554419663 0 0 0 0 0 0 0),(word 1053014023 0 0 0 0 0 0 0),(word 416221675 0 0 0 0 0 0 0),(word 825955677 1065429324 1168630567 1380513662 0 0 0 0),(word 1775758589 1532043197 417518524 1193973684 0 0 0 0),(word 2122279915 2032211543 974554862 725133972 0 0 0 0)]
theorem First20Word1 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨71479,by omega⟩ : Fin 262144) 1)) = First20Slot1 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First20Packed0 First20Packed1 First20Decode0 First20Decode1 1]
  funext l
  fin_cases l <;> rfl
def First20Slot2 : Fin 29 → WideExact := ![(word 720475959 0 0 0 0 0 0 0),(word 881623164 0 0 0 0 0 0 0),(word 775471745 0 0 0 0 0 0 0),(word 601322536 0 0 0 0 0 0 0),(word 177775942 0 0 0 0 0 0 0),(word 1711665587 0 0 0 0 0 0 0),(word 1375441282 0 0 0 0 0 0 0),(word 188861962 0 0 0 0 0 0 0),(word 823421956 0 0 0 0 0 0 0),(word 1526084850 0 0 0 0 0 0 0),(word 713726595 0 0 0 0 0 0 0),(word 1016478435 0 0 0 0 0 0 0),(word 846167599 0 0 0 0 0 0 0),(word 24778841 0 0 0 0 0 0 0),(word 1043094103 0 0 0 0 0 0 0),(word 240923131 0 0 0 0 0 0 0),(word 461914291 0 0 0 0 0 0 0),(word 362290835 0 0 0 0 0 0 0),(word 1895979030 0 0 0 0 0 0 0),(word 1116815168 0 0 0 0 0 0 0),(word 191395318 0 0 0 0 0 0 0),(word 1084476848 0 0 0 0 0 0 0),(word 1383096867 0 0 0 0 0 0 0),(word 1396538791 0 0 0 0 0 0 0),(word 860877907 0 0 0 0 0 0 0),(word 984039413 0 0 0 0 0 0 0),(word 1604080280 614714763 1594068083 1400940443 0 0 0 0),(word 444867110 2049251909 1877871082 898092741 0 0 0 0),(word 4852534 1261885705 550436518 868325076 0 0 0 0)]
theorem First20Word2 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨71479,by omega⟩ : Fin 262144) 2)) = First20Slot2 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First20Packed0 First20Packed1 First20Decode0 First20Decode1 2]
  funext l
  fin_cases l <;> rfl
def First20Slot3 : Fin 29 → WideExact := ![(word 1587595741 0 0 0 0 0 0 0),(word 526559762 0 0 0 0 0 0 0),(word 1914556780 0 0 0 0 0 0 0),(word 1344008108 0 0 0 0 0 0 0),(word 1466342772 0 0 0 0 0 0 0),(word 293671584 0 0 0 0 0 0 0),(word 2041137592 0 0 0 0 0 0 0),(word 660363807 0 0 0 0 0 0 0),(word 1998301092 0 0 0 0 0 0 0),(word 1154762905 0 0 0 0 0 0 0),(word 465278189 0 0 0 0 0 0 0),(word 769611854 0 0 0 0 0 0 0),(word 2009940262 0 0 0 0 0 0 0),(word 1001993307 0 0 0 0 0 0 0),(word 2130552549 0 0 0 0 0 0 0),(word 1948703858 0 0 0 0 0 0 0),(word 1252836956 0 0 0 0 0 0 0),(word 1441874025 0 0 0 0 0 0 0),(word 1318422628 0 0 0 0 0 0 0),(word 241225508 0 0 0 0 0 0 0),(word 51898351 0 0 0 0 0 0 0),(word 443605945 0 0 0 0 0 0 0),(word 1170522090 0 0 0 0 0 0 0),(word 954847125 0 0 0 0 0 0 0),(word 929065735 0 0 0 0 0 0 0),(word 1469544933 0 0 0 0 0 0 0),(word 1710894483 712763853 1782078699 2050565630 0 0 0 0),(word 1812764691 126300710 1011991439 1581155754 0 0 0 0),(word 1014757821 1610837739 650432974 1481165409 0 0 0 0)]
theorem First20Word3 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨71479,by omega⟩ : Fin 262144) 3)) = First20Slot3 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First20Packed0 First20Packed1 First20Decode0 First20Decode1 3]
  funext l
  fin_cases l <;> rfl
#print axioms First20Decode0
#print axioms First20Decode1
#print axioms First20Word0
#print axioms First20Word1
#print axioms First20Word2
#print axioms First20Word3
end AspisRefine.PinnedArithmetic
