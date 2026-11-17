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
def First19C1 : MixedLeafEncoding.C1 := ![(![1983801668,1620385370,245236172,574513339,309769849,1279281994,1537540470,2052184665,292840761,4725508,1495141490,926044248,1237111476,26606344,103595676,992855736,201354188,601461707,1175777297,608701472,428707663,1821627687,44150719,1281561477,432458308,1777492285],⟨⟨1801274406,354474017⟩,⟨482253957,410055169⟩⟩),(![23263407,1295622726,924336311,654954050,2009527368,886382500,419226041,231191067,182413963,1018750352,1701462475,414730673,441597653,546927776,1163600936,1623375323,466899367,1986046164,1975814673,457129400,1762215597,27031745,525666059,1616822775,39789278,1052837203],⟨⟨1016589382,688146061⟩,⟨445895054,134761874⟩⟩),(![1220255078,121927031,1024506978,943216185,2029987398,297824549,1661271991,461872345,1434809102,1491341789,38716480,975476381,980113307,919913180,1846830840,1691687637,1460241527,723380753,1216603233,1956624938,437597800,808931872,667480005,826830377,2090625984,360637392],⟨⟨1502668324,1248574791⟩,⟨1748138084,200383463⟩⟩),(![1585040679,369670302,1005060766,1132029593,392966825,220482461,1913349802,1029168549,193478438,379085554,2092780921,17910298,396264273,1400972143,150157134,2043033276,267822185,94969571,1124236591,1952588466,1887333051,1091644542,385929983,217146829,1287509537,1972186995],⟨⟨985928603,103945987⟩,⟨1471946335,1584520987⟩⟩)]
def First19C2 : MixedLeafEncoding.C2 := ![![⟨⟨1023876542,1534737528⟩,⟨791152525,877064648⟩⟩,⟨⟨1444324196,743644530⟩,⟨1096566307,454284240⟩⟩],![⟨⟨1375278277,2047814886⟩,⟨1772846432,2020446149⟩⟩,⟨⟨1629536940,1391964467⟩,⟨1891464043,1294415956⟩⟩],![⟨⟨1890206571,2104374008⟩,⟨1976187615,246386569⟩⟩,⟨⟨100750986,1546355159⟩,⟨1794916907,2067865389⟩⟩],![⟨⟨1586640092,458947903⟩,⟨290612818,871856393⟩⟩,⟨⟨1765646053,1097631150⟩,⟨260490721,2014728051⟩⟩]]
theorem First19EncodeSlot0 : MixedLeafEncoding.encodeC1Slot (First19C1 0) = octets [68,105,62,118,90,30,149,96,204,1,158,14,187,96,62,34,121,182,118,18,74,75,64,76,118,1,165,91,89,218,81,122,57,101,116,17,4,27,72,0,114,12,30,89,88,80,50,55,180,210,188,73,8,251,149,1,156,190,44,6,184,198,45,59,204,107,0,12,203,147,217,35,17,240,20,70,32,12,72,36,79,143,141,25,39,213,147,108,191,175,161,2,133,19,99,76,68,202,198,25,61,97,242,105,38,68,93,107,33,216,32,21,133,156,190,28,1,242,112,24] := by rfl
theorem First19EncodeSlot1 : MixedLeafEncoding.encodeC1Slot (First19C1 1) = octets [175,248,98,1,70,162,57,77,183,64,24,55,66,206,9,39,72,244,198,119,164,31,213,52,185,225,252,24,27,178,199,13,139,106,223,10,144,229,184,60,203,65,106,101,177,73,184,24,213,62,82,26,160,116,153,32,40,36,91,69,219,189,194,96,167,81,212,27,212,168,96,118,17,138,196,117,184,61,63,27,173,70,9,105,193,120,156,1,11,7,85,31,247,193,94,96,222,34,95,2,83,5,193,62,70,236,151,60,141,70,4,41,142,209,147,26,146,77,8,8] := by rfl
theorem First19EncodeSlot2 : MixedLeafEncoding.encodeC1Slot (First19C1 2) = octets [102,157,187,72,119,117,68,7,98,188,16,61,57,86,56,56,70,38,255,120,37,113,192,17,183,255,4,99,217,156,135,27,14,115,133,85,221,17,228,88,64,196,78,2,157,150,36,58,155,87,107,58,220,194,212,54,248,102,20,110,213,26,213,100,119,132,9,87,17,234,29,43,97,228,131,72,42,186,159,116,104,54,21,26,32,82,55,48,197,239,200,39,41,110,72,49,192,107,156,124,208,227,126,21,36,230,144,89,71,189,107,74,100,120,50,104,231,155,241,11] := by rfl
theorem First19EncodeSlot3 : MixedLeafEncoding.encodeC1Slot (First19C1 3) = octets [39,205,121,94,158,184,8,22,158,2,232,59,153,102,121,67,169,50,108,23,157,75,36,13,170,102,11,114,165,221,87,61,38,63,136,11,242,98,152,22,121,77,189,124,26,74,17,1,81,131,158,23,111,35,129,83,78,55,243,8,188,54,198,121,105,164,246,15,227,30,169,5,47,125,2,67,178,34,98,116,187,106,126,112,126,44,17,65,255,210,0,23,205,101,241,12,33,214,189,76,115,47,141,117,155,19,196,58,3,23,50,6,95,30,188,87,27,223,113,94] := by rfl
theorem First19Selected0 : selectedPosition pinnedQueries 0 165038 = some 19 := by rfl
theorem First19Packed0 : packed pinnedParsed pinnedQueries 0 165038 = some (slice proofBytes 25863 480) := by
  exact packed_first_selected _ _ 0 165038 19 (by omega) First19Selected0
theorem First19Decode0 : MixedLeafDecoder.decodeC1 (slice proofBytes 25863 480) = some First19C1 := by
  rw [leaf0_19Payload]
  apply (MixedLeafDecoder.decodeC1_eq_some_iff _ _).mpr
  change MixedLeafEncoding.encodeC1Slot (First19C1 0) ++ (MixedLeafEncoding.encodeC1Slot (First19C1 1) ++ (MixedLeafEncoding.encodeC1Slot (First19C1 2) ++ (MixedLeafEncoding.encodeC1Slot (First19C1 3) ++ []))) = _
  rw [First19EncodeSlot0,First19EncodeSlot1,First19EncodeSlot2,First19EncodeSlot3]
  apply eq_from_slices 8 64 _ _ (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega) (by simp only [List.length_append,octets_length,List.length_cons,List.length_nil]; omega)
  intro k hk
  interval_cases k
  all_goals simp only [slice,List.drop_append,List.take_append,take_octets,drop_octets,nil_octets,octets_length,List.length_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.drop_nil,List.take_succ_cons,List.take_zero,List.take_nil,List.nil_append,List.append_nil,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul] <;> rfl
theorem First19Selected1 : selectedPosition pinnedQueries 1 165038 = some 19 := by rfl
theorem First19Packed1 : packed pinnedParsed pinnedQueries 1 165038 = some (slice proofBytes 26343 128) := by
  exact packed_first_selected _ _ 1 165038 19 (by omega) First19Selected1
theorem First19Decode1 : MixedLeafDecoder.decodeC2 (slice proofBytes 26343 128) = some First19C2 := by
  rw [leaf1_19Payload]
  apply (MixedLeafDecoder.decodeC2_eq_some_iff _ _).mpr
  rfl
def First19Slot0 : Fin 29 → WideExact := ![(word 1983801668 0 0 0 0 0 0 0),(word 1620385370 0 0 0 0 0 0 0),(word 245236172 0 0 0 0 0 0 0),(word 574513339 0 0 0 0 0 0 0),(word 309769849 0 0 0 0 0 0 0),(word 1279281994 0 0 0 0 0 0 0),(word 1537540470 0 0 0 0 0 0 0),(word 2052184665 0 0 0 0 0 0 0),(word 292840761 0 0 0 0 0 0 0),(word 4725508 0 0 0 0 0 0 0),(word 1495141490 0 0 0 0 0 0 0),(word 926044248 0 0 0 0 0 0 0),(word 1237111476 0 0 0 0 0 0 0),(word 26606344 0 0 0 0 0 0 0),(word 103595676 0 0 0 0 0 0 0),(word 992855736 0 0 0 0 0 0 0),(word 201354188 0 0 0 0 0 0 0),(word 601461707 0 0 0 0 0 0 0),(word 1175777297 0 0 0 0 0 0 0),(word 608701472 0 0 0 0 0 0 0),(word 428707663 0 0 0 0 0 0 0),(word 1821627687 0 0 0 0 0 0 0),(word 44150719 0 0 0 0 0 0 0),(word 1281561477 0 0 0 0 0 0 0),(word 432458308 0 0 0 0 0 0 0),(word 1777492285 0 0 0 0 0 0 0),(word 1023876542 1534737528 791152525 877064648 0 0 0 0),(word 1444324196 743644530 1096566307 454284240 0 0 0 0),(word 1801274406 354474017 482253957 410055169 0 0 0 0)]
theorem First19Word0 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨165038,by omega⟩ : Fin 262144) 0)) = First19Slot0 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First19Packed0 First19Packed1 First19Decode0 First19Decode1 0]
  funext l
  fin_cases l <;> rfl
def First19Slot1 : Fin 29 → WideExact := ![(word 23263407 0 0 0 0 0 0 0),(word 1295622726 0 0 0 0 0 0 0),(word 924336311 0 0 0 0 0 0 0),(word 654954050 0 0 0 0 0 0 0),(word 2009527368 0 0 0 0 0 0 0),(word 886382500 0 0 0 0 0 0 0),(word 419226041 0 0 0 0 0 0 0),(word 231191067 0 0 0 0 0 0 0),(word 182413963 0 0 0 0 0 0 0),(word 1018750352 0 0 0 0 0 0 0),(word 1701462475 0 0 0 0 0 0 0),(word 414730673 0 0 0 0 0 0 0),(word 441597653 0 0 0 0 0 0 0),(word 546927776 0 0 0 0 0 0 0),(word 1163600936 0 0 0 0 0 0 0),(word 1623375323 0 0 0 0 0 0 0),(word 466899367 0 0 0 0 0 0 0),(word 1986046164 0 0 0 0 0 0 0),(word 1975814673 0 0 0 0 0 0 0),(word 457129400 0 0 0 0 0 0 0),(word 1762215597 0 0 0 0 0 0 0),(word 27031745 0 0 0 0 0 0 0),(word 525666059 0 0 0 0 0 0 0),(word 1616822775 0 0 0 0 0 0 0),(word 39789278 0 0 0 0 0 0 0),(word 1052837203 0 0 0 0 0 0 0),(word 1375278277 2047814886 1772846432 2020446149 0 0 0 0),(word 1629536940 1391964467 1891464043 1294415956 0 0 0 0),(word 1016589382 688146061 445895054 134761874 0 0 0 0)]
theorem First19Word1 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨165038,by omega⟩ : Fin 262144) 1)) = First19Slot1 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First19Packed0 First19Packed1 First19Decode0 First19Decode1 1]
  funext l
  fin_cases l <;> rfl
def First19Slot2 : Fin 29 → WideExact := ![(word 1220255078 0 0 0 0 0 0 0),(word 121927031 0 0 0 0 0 0 0),(word 1024506978 0 0 0 0 0 0 0),(word 943216185 0 0 0 0 0 0 0),(word 2029987398 0 0 0 0 0 0 0),(word 297824549 0 0 0 0 0 0 0),(word 1661271991 0 0 0 0 0 0 0),(word 461872345 0 0 0 0 0 0 0),(word 1434809102 0 0 0 0 0 0 0),(word 1491341789 0 0 0 0 0 0 0),(word 38716480 0 0 0 0 0 0 0),(word 975476381 0 0 0 0 0 0 0),(word 980113307 0 0 0 0 0 0 0),(word 919913180 0 0 0 0 0 0 0),(word 1846830840 0 0 0 0 0 0 0),(word 1691687637 0 0 0 0 0 0 0),(word 1460241527 0 0 0 0 0 0 0),(word 723380753 0 0 0 0 0 0 0),(word 1216603233 0 0 0 0 0 0 0),(word 1956624938 0 0 0 0 0 0 0),(word 437597800 0 0 0 0 0 0 0),(word 808931872 0 0 0 0 0 0 0),(word 667480005 0 0 0 0 0 0 0),(word 826830377 0 0 0 0 0 0 0),(word 2090625984 0 0 0 0 0 0 0),(word 360637392 0 0 0 0 0 0 0),(word 1890206571 2104374008 1976187615 246386569 0 0 0 0),(word 100750986 1546355159 1794916907 2067865389 0 0 0 0),(word 1502668324 1248574791 1748138084 200383463 0 0 0 0)]
theorem First19Word2 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨165038,by omega⟩ : Fin 262144) 2)) = First19Slot2 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First19Packed0 First19Packed1 First19Decode0 First19Decode1 2]
  funext l
  fin_cases l <;> rfl
def First19Slot3 : Fin 29 → WideExact := ![(word 1585040679 0 0 0 0 0 0 0),(word 369670302 0 0 0 0 0 0 0),(word 1005060766 0 0 0 0 0 0 0),(word 1132029593 0 0 0 0 0 0 0),(word 392966825 0 0 0 0 0 0 0),(word 220482461 0 0 0 0 0 0 0),(word 1913349802 0 0 0 0 0 0 0),(word 1029168549 0 0 0 0 0 0 0),(word 193478438 0 0 0 0 0 0 0),(word 379085554 0 0 0 0 0 0 0),(word 2092780921 0 0 0 0 0 0 0),(word 17910298 0 0 0 0 0 0 0),(word 396264273 0 0 0 0 0 0 0),(word 1400972143 0 0 0 0 0 0 0),(word 150157134 0 0 0 0 0 0 0),(word 2043033276 0 0 0 0 0 0 0),(word 267822185 0 0 0 0 0 0 0),(word 94969571 0 0 0 0 0 0 0),(word 1124236591 0 0 0 0 0 0 0),(word 1952588466 0 0 0 0 0 0 0),(word 1887333051 0 0 0 0 0 0 0),(word 1091644542 0 0 0 0 0 0 0),(word 385929983 0 0 0 0 0 0 0),(word 217146829 0 0 0 0 0 0 0),(word 1287509537 0 0 0 0 0 0 0),(word 1972186995 0 0 0 0 0 0 0),(word 1586640092 458947903 290612818 871856393 0 0 0 0),(word 1765646053 1097631150 260490721 2014728051 0 0 0 0),(word 985928603 103945987 1471946335 1584520987 0 0 0 0)]
theorem First19Word3 : (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2 l
    (AspisR1.childIndex (⟨165038,by omega⟩ : Fin 262144) 3)) = First19Slot3 := by
  rw [first_typed_fibre _ _ _ _ _ _ _ First19Packed0 First19Packed1 First19Decode0 First19Decode1 3]
  funext l
  fin_cases l <;> rfl
#print axioms First19Decode0
#print axioms First19Decode1
#print axioms First19Word0
#print axioms First19Word1
#print axioms First19Word2
#print axioms First19Word3
end AspisRefine.PinnedArithmetic
