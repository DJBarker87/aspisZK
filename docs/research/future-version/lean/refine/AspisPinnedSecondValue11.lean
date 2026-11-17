import AspisPinnedSecondGeometry11
import AspisPinnedSecondFoldReconstruction
import AspisPinnedTree2LeafGroup02
import AspisPinnedOpeningDigits30
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes
def Second11Leaf : Fin 4 → WideExact := ![(word 1903128792 1987224771 831631491 1211252327 203653453 684277135 1527734528 706496000),(word 1426589173 1452854996 1466459279 1328618026 617451604 1457355003 132490676 1381565056),(word 1241835075 2017812761 913090946 630778328 973041853 641672511 931416238 364786098),(word 458988275 1970103440 338411925 222566714 1104524030 118652654 166016630 1369642306)]
def Second11Coefficients : Fin 4 → WideExact := ![(word 720764417 1856998992 1424269322 311432937 724667735 188618414 689414518 955622365),(word 912103338 1990841735 2096450539 1018697392 398587567 357892480 1793424129 180117455),(word 128553296 700697611 1589414769 2126425568 505581755 1668833146 1647379336 1622808963),(word 858889339 1056608650 1437556253 135471915 56158550 1294134474 1580071064 807950280)]
theorem Second11Selected : selectedPosition pinnedQueries 2 31550 = some 11 := by rfl
theorem Second11Packed : packed pinnedParsed pinnedQueries 2 31550 = some (slice proofBytes 19879 128) := by
  exact packed_second_selected pinnedParsed pinnedQueries 31550 11 Second11Selected
theorem Second11Decode : FoldedLeafCodec.decodeFolded (slice proofBytes 19879 128) = some Second11Leaf := by
  rw [leaf2_11Payload]
  apply (FoldedLeafCodec.decodeFolded_eq_some_iff _ _).mpr
  refine ⟨by rfl,?_⟩
  intro j
  fin_cases j
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
theorem Second11Fibre : (fun t => (words pinnedParsed pinnedQueries).final
    (AspisR1.childIndex (⟨31550,by omega⟩ : Fin 65536) t)) = Second11Leaf :=
  selected_final_fibre _ _ _ _ _ Second11Packed Second11Decode
theorem Second11X0 : SecondFoldRestoration.x0 (K := WideExact) ⟨31550,by omega⟩ = (word 1496021610 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x0
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨126200,by omega⟩) = _
  rw [SecondGeometry11X0]
  rfl
theorem Second11X1 : SecondFoldRestoration.x1 (K := WideExact) ⟨31550,by omega⟩ = (word 997774487 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x1
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨126202,by omega⟩) = _
  rw [SecondGeometry11X1]
  rfl
theorem Second11X2 : SecondFoldRestoration.x2 (K := WideExact) ⟨31550,by omega⟩ = (word 411529672 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x2
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine17X ⟨63100,by omega⟩) = _
  rw [SecondGeometry11X2]
  rfl
theorem Second11Plus0 : (word 720764417 1856998992 1424269322 311432937 724667735 188618414 689414518 955622365) + (word 411529672 0 0 0 0 0 0 0) * (word 128553296 700697611 1589414769 2126425568 505581755 1668833146 1647379336 1622808963) = (word 591117159 646298060 1149045385 196193353 1484294352 1070816069 830112602 1044030528) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (52903496458163329) 591117159 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (288357859883012584) 646298060 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (654091339982795090) 1149045385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (875087216842886633) 196193353 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (208061894529002095) 1484294352 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (686774357384726526) 1070816069 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (677945478493072310) 830112602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (667834041217672501) 1044030528 2147483647).mpr (by norm_num)
theorem Second11Product0 : (word 0 0 0 0 0 0 0 0) + (word 411529672 0 0 0 0 0 0 0) * (word 128553296 700697611 1589414769 2126425568 505581755 1668833146 1647379336 1622808963) = (word 2017836389 936782715 1872259710 2032244063 759626617 882197655 140698084 88408163) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (52903495737398912) 2017836389 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (288357858026013592) 936782715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (654091338558525768) 1872259710 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (875087216531453696) 2032244063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (208061893804334360) 759626617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (686774357196108112) 882197655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (677945477803657792) 140698084 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (667834040262050136) 88408163 2147483647).mpr (by norm_num)
theorem Second11Minus0 : (word 720764417 1856998992 1424269322 311432937 724667735 188618414 689414518 955622365) - (word 2017836389 936782715 1872259710 2032244063 759626617 882197655 140698084 88408163) = (word 850411675 920216277 1699493259 426672521 2112524765 1453904406 548716434 867214202) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1297071972) 850411675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-447990388) 1699493259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1720811126) 426672521 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-34958882) 2112524765 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-693579241) 1453904406 2147483647).mpr (by norm_num)
theorem Second11Plus1 : (word 912103338 1990841735 2096450539 1018697392 398587567 357892480 1793424129 180117455) + (word 411529672 0 0 0 0 0 0 0) * (word 858889339 1056608650 1437556253 135471915 56158550 1294134474 1580071064 807950280) = (word 836672494 8458979 1077423193 325758269 288714335 544298269 868159634 213041632) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (353458448875070146) 836672494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (434825813157704535) 8458979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (591597055375089555) 1077423193 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (55750713763859272) 325758269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23110910060083167) 288714335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (532574735967005008) 544298269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (650246128498035137) 868159634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (332495513900825615) 213041632 2147483647).mpr (by norm_num)
theorem Second11Product1 : (word 0 0 0 0 0 0 0 0) + (word 411529672 0 0 0 0 0 0 0) * (word 858889339 1056608650 1437556253 135471915 56158550 1294134474 1580071064 807950280) = (word 2072052803 165100891 1128456301 1454544524 2037610415 186405789 1222219152 32924177) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (353458447962966808) 2072052803 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (434825811166862800) 165100891 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (591597053278639016) 1128456301 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (55750712745161880) 1454544524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23110909661495600) 2037610415 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (532574735609112528) 186405789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (650246126704611008) 1222219152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (332495513720708160) 32924177 2147483647).mpr (by norm_num)
theorem Second11Minus1 : (word 912103338 1990841735 2096450539 1018697392 398587567 357892480 1793424129 180117455) - (word 2072052803 165100891 1128456301 1454544524 2037610415 186405789 1222219152 32924177) = (word 987534182 1825740844 967994238 1711636515 508460799 171486691 571204977 147193278) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1159949465) 987534182 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-435847132) 1711636515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1639022848) 508460799 2147483647).mpr (by norm_num)
theorem Second11Evaluation0 : (word 591117159 646298060 1149045385 196193353 1484294352 1070816069 830112602 1044030528) + (word 1496021610 0 0 0 0 0 0 0) * (word 836672494 8458979 1077423193 325758269 288714335 544298269 868159634 213041632) = (word 1903128792 1987224771 831631491 1211252327 203653453 684277135 1527734528 706496000) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1251680132107712499) 1903128792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12654816028834250) 1987224771 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1611848380992246115) 831631491 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (487341410256386443) 1211252327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (431922885761073702) 203653453 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (814281973780409159) 684277135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1298785574223803342) 1527734528 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (318714886345698048) 706496000 2147483647).mpr (by norm_num)
theorem Second11EvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 1496021610 0 0 0 0 0 0 0) * (word 836672494 8458979 1077423193 325758269 288714335 544298269 868159634 213041632) = (word 1312011633 1340926711 1830069753 1015058974 866842748 1760944713 697621926 1809949119) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1251680131516595340) 1312011633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12654815382536190) 1340926711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1611848379843200730) 1830069753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (487341410060193090) 1015058974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (431922884276779350) 866842748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (814281972709593090) 1760944713 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1298785573393690740) 697621926 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (318714885301667520) 1809949119 2147483647).mpr (by norm_num)
theorem Second11Evaluation1 : (word 591117159 646298060 1149045385 196193353 1484294352 1070816069 830112602 1044030528) - (word 1312011633 1340926711 1830069753 1015058974 866842748 1760944713 697621926 1809949119) = (word 1426589173 1452854996 1466459279 1328618026 617451604 1457355003 132490676 1381565056) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-720894474) 1426589173 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-694628651) 1452854996 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-681024368) 1466459279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-818865621) 1328618026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-690128644) 1457355003 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-765918591) 1381565056 2147483647).mpr (by norm_num)
theorem Second11Evaluation2 : (word 850411675 920216277 1699493259 426672521 2112524765 1453904406 548716434 867214202) + (word 997774487 0 0 0 0 0 0 0) * (word 987534182 1825740844 967994238 1711636515 508460799 171486691 571204977 147193278) = (word 1241835075 2017812761 913090946 630778328 973041853 641672511 931416238 364786098) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (985336412690426309) 1241835075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1821677634937263305) 2017812761 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (965839955938899165) 913090946 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1707827246111265326) 630778328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (507329214994359878) 973041853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (171105046593756923) 641672511 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (569933753446738233) 931416238 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (146865698313512588) 364786098 2147483647).mpr (by norm_num)
theorem Second11EvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 997774487 0 0 0 0 0 0 0) * (word 987534182 1825740844 967994238 1711636515 508460799 171486691 571204977 147193278) = (word 391423400 1097596484 1361081334 204105807 1008000735 1335251752 382699804 1645055543) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (985336411840014634) 391423400 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1821677634017047028) 1097596484 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (965839954239405906) 1361081334 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1707827245684592805) 204105807 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (507329212881835113) 1008000735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (171105045139852517) 1335251752 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (569933752898021799) 382699804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (146865697446298386) 1645055543 2147483647).mpr (by norm_num)
theorem Second11Evaluation3 : (word 850411675 920216277 1699493259 426672521 2112524765 1453904406 548716434 867214202) - (word 391423400 1097596484 1361081334 204105807 1008000735 1335251752 382699804 1645055543) = (word 458988275 1970103440 338411925 222566714 1104524030 118652654 166016630 1369642306) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-177380207) 1970103440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-777841341) 1369642306 2147483647).mpr (by norm_num)
theorem Second11Evaluation : AspisV5FriConcreteEncoderCommutation.radix4Evaluate
    (SecondFoldRestoration.x0 ⟨31550,by omega⟩) (SecondFoldRestoration.x1 ⟨31550,by omega⟩)
    (SecondFoldRestoration.x2 ⟨31550,by omega⟩) Second11Coefficients = Second11Leaf := by
  rw [Second11X0,Second11X1,Second11X2]
  unfold Second11Coefficients
  rw [radix4_evaluate_normalized]
  rw [Second11Plus0,Second11Plus1]
  have p0 : (word 411529672 0 0 0 0 0 0 0) * (word 128553296 700697611 1589414769 2126425568 505581755 1668833146 1647379336 1622808963) = (word 2017836389 936782715 1872259710 2032244063 759626617 882197655 140698084 88408163) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second11Product0
  have p1 : (word 411529672 0 0 0 0 0 0 0) * (word 858889339 1056608650 1437556253 135471915 56158550 1294134474 1580071064 807950280) = (word 2072052803 165100891 1128456301 1454544524 2037610415 186405789 1222219152 32924177) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second11Product1
  rw [p0,p1,Second11Minus0,Second11Minus1]
  have ep1 : (word 1496021610 0 0 0 0 0 0 0) * (word 836672494 8458979 1077423193 325758269 288714335 544298269 868159634 213041632) = (word 1312011633 1340926711 1830069753 1015058974 866842748 1760944713 697621926 1809949119) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second11EvalProduct1
  have ep3 : (word 997774487 0 0 0 0 0 0 0) * (word 987534182 1825740844 967994238 1711636515 508460799 171486691 571204977 147193278) = (word 391423400 1097596484 1361081334 204105807 1008000735 1335251752 382699804 1645055543) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second11EvalProduct3
  rw [Second11Evaluation0,Second11Evaluation2,ep1,ep3,Second11Evaluation1,Second11Evaluation3]
  rfl
theorem Second11HornerCell3 : (word 858889339 1056608650 1437556253 135471915 56158550 1294134474 1580071064 807950280) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 0 0 0 0 0 0 0 0) = (word 858889339 1056608650 1437556253 135471915 56158550 1294134474 1580071064 807950280) := by
  rw [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,mul_zero,add_zero]
theorem Second11HornerCell2 : (word 128553296 700697611 1589414769 2126425568 505581755 1668833146 1647379336 1622808963) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 858889339 1056608650 1437556253 135471915 56158550 1294134474 1580071064 807950280) = (word 1133792954 449908966 995647813 1922737838 34116486 1380983551 1473269768 194157159) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8012448870951276972) 1133792954 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14146544023936684854) 449908966 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1681519964218700731) 995647813 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13558925839550427199) 1922737838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1063342923815578359) 34116486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17573093159931464893) 1380983551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1960828733562800472) 1473269768 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8589981175704395177) 194157159 2147483647).mpr (by norm_num)
theorem Second11HornerCell1 : (word 912103338 1990841735 2096450539 1018697392 398587567 357892480 1793424129 180117455) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1133792954 449908966 995647813 1922737838 34116486 1380983551 1473269768 194157159) = (word 1834072530 762661816 1231704038 2037748167 1240142567 379180557 36092692 1218821193) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10731769240925271971) 1834072530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12229616927420752924) 762661816 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (976722421980481578) 1231704038 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15266432064257985437) 2037748167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-9320668317727430703) 1240142567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17087470615122939406) 379180557 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (724998989740985753) 36092692 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7752033712652171546) 1218821193 2147483647).mpr (by norm_num)
theorem Second11HornerCell0 : (word 720764417 1856998992 1424269322 311432937 724667735 188618414 689414518 955622365) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1834072530 762661816 1231704038 2037748167 1240142567 379180557 36092692 1218821193) = (word 1109477822 621119828 2062178790 335301057 1874421353 852753409 464367077 1438381432) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6151078855427009278) 1109477822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14354048486232417081) 621119828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3977664058968941906) 2062178790 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10583683993477755062) 335301057 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-10359781732709559394) 1874421353 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14843080957276818692) 852753409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (137761447934088008) 464367077 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12123937829750977285) 1438381432 2147483647).mpr (by norm_num)
def Second11Value : WideExact := (word 1109477822 621119828 2062178790 335301057 1874421353 852753409 464367077 1438381432)
attribute [local irreducible] horner word
def Second11Tail4 : List WideExact := []
theorem Second11Horner4 : horner Opening1Point Second11Tail4 = (word 0 0 0 0 0 0 0 0) := by rw [Second11Tail4,horner,word]; rfl
def Second11Tail3 : List WideExact := (word 858889339 1056608650 1437556253 135471915 56158550 1294134474 1580071064 807950280) :: Second11Tail4
theorem Second11Horner3 : horner Opening1Point Second11Tail3 = (word 858889339 1056608650 1437556253 135471915 56158550 1294134474 1580071064 807950280) := by
  rw [Second11Tail3]
  exact horner_step _ _ _ _ _ Second11Horner4 Second11HornerCell3
def Second11Tail2 : List WideExact := (word 128553296 700697611 1589414769 2126425568 505581755 1668833146 1647379336 1622808963) :: Second11Tail3
theorem Second11Horner2 : horner Opening1Point Second11Tail2 = (word 1133792954 449908966 995647813 1922737838 34116486 1380983551 1473269768 194157159) := by
  rw [Second11Tail2]
  exact horner_step _ _ _ _ _ Second11Horner3 Second11HornerCell2
def Second11Tail1 : List WideExact := (word 912103338 1990841735 2096450539 1018697392 398587567 357892480 1793424129 180117455) :: Second11Tail2
theorem Second11Horner1 : horner Opening1Point Second11Tail1 = (word 1834072530 762661816 1231704038 2037748167 1240142567 379180557 36092692 1218821193) := by
  rw [Second11Tail1]
  exact horner_step _ _ _ _ _ Second11Horner2 Second11HornerCell1
def Second11Tail0 : List WideExact := (word 720764417 1856998992 1424269322 311432937 724667735 188618414 689414518 955622365) :: Second11Tail1
theorem Second11Horner0 : horner Opening1Point Second11Tail0 = (word 1109477822 621119828 2062178790 335301057 1874421353 852753409 464367077 1438381432) := by
  rw [Second11Tail0]
  exact horner_step _ _ _ _ _ Second11Horner1 Second11HornerCell0
theorem Second11Spine : List.ofFn Second11Coefficients = Second11Tail0 := by rfl
theorem Second11Horner : horner Opening1Point (List.ofFn Second11Coefficients) = Second11Value := by
  rw [Second11Spine,Second11Horner0,Second11Value]
attribute [local irreducible] words
theorem Second11Actual : AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point
    (AspisR1.parentIndex (pinnedQueries ⟨11,by omega⟩)) = Second11Value := by
  have hc := second_channels (words pinnedParsed pinnedQueries).final
    (⟨31550,by omega⟩ : Fin 65536) Second11Coefficients
    (Second11Fibre.trans Second11Evaluation.symm)
  change AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point ⟨31550,by omega⟩ = _
  rw [second_curve_horner _ _ _ _ hc,Second11Horner]
#print axioms Second11Selected
#print axioms Second11Packed
#print axioms Second11Decode
#print axioms Second11Fibre
#print axioms Second11X0
#print axioms Second11X1
#print axioms Second11X2
#print axioms Second11Evaluation
#print axioms Second11Horner
#print axioms Second11Actual
end AspisRefine.PinnedArithmetic
