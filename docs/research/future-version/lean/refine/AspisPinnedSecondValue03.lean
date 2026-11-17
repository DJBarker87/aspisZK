import AspisPinnedSecondGeometry03
import AspisPinnedSecondFoldReconstruction
import AspisPinnedTree2LeafGroup00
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
def Second03Leaf : Fin 4 → WideExact := ![(word 521611371 1917182718 1101102079 1410273161 556473653 1566076000 2007026357 515759139),(word 1229035899 1446263545 840781188 2056146891 286185204 128145788 107441349 121600591),(word 1257314670 664375803 2048986201 98174361 860718314 802807845 330079260 1472621434),(word 822075722 1298176127 965964650 981422407 1569440503 2032845351 590236152 694411524)]
def Second03Coefficients : Fin 4 → WideExact := ![(word 2031251239 1868370460 165466706 1136504205 1891946242 1132468746 1832437603 701098172),(word 716492755 1544520885 943713665 1352063590 365557674 1729407526 2143407059 189839450),(word 1103619358 698959514 1616812284 698881590 1321539095 1055837090 1107815094 570944546),(word 36403449 832142439 1882628595 1652529320 1399709478 1086308869 144403646 190288454)]
theorem Second03Selected : selectedPosition pinnedQueries 2 9892 = some 3 := by rfl
theorem Second03Packed : packed pinnedParsed pinnedQueries 2 9892 = some (slice proofBytes 13223 128) := by
  exact packed_second_selected pinnedParsed pinnedQueries 9892 3 Second03Selected
theorem Second03Decode : FoldedLeafCodec.decodeFolded (slice proofBytes 13223 128) = some Second03Leaf := by
  rw [leaf2_3Payload]
  apply (FoldedLeafCodec.decodeFolded_eq_some_iff _ _).mpr
  refine ⟨by rfl,?_⟩
  intro j
  fin_cases j
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
theorem Second03Fibre : (fun t => (words pinnedParsed pinnedQueries).final
    (AspisR1.childIndex (⟨9892,by omega⟩ : Fin 65536) t)) = Second03Leaf :=
  selected_final_fibre _ _ _ _ _ Second03Packed Second03Decode
theorem Second03X0 : SecondFoldRestoration.x0 (K := WideExact) ⟨9892,by omega⟩ = (word 402890857 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x0
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨39568,by omega⟩) = _
  rw [SecondGeometry03X0]
  rfl
theorem Second03X1 : SecondFoldRestoration.x1 (K := WideExact) ⟨9892,by omega⟩ = (word 6960140 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x1
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨39570,by omega⟩) = _
  rw [SecondGeometry03X1]
  rfl
theorem Second03X2 : SecondFoldRestoration.x2 (K := WideExact) ⟨9892,by omega⟩ = (word 922062500 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x2
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine17X ⟨19784,by omega⟩) = _
  rw [SecondGeometry03X2]
  rfl
theorem Second03Plus0 : (word 2031251239 1868370460 165466706 1136504205 1891946242 1132468746 1832437603 701098172) + (word 922062500 0 0 0 0 0 0 0) * (word 1103619358 698959514 1616812284 698881590 1321539095 1055837090 1107815094 570944546) = (word 875323635 607981308 2044683457 1733210026 1495071252 847110894 1057233853 318679865) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1017606026317126239) 875323635 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (644484358745995460) 607981308 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1490801976781216706) 2044683457 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (644412507215879205) 1733210026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1218541643675383742) 1495071252 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (973547787930593746) 847110894 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1021474756943812603) 1057233853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (526446556147223172) 318679865 2147483647).mpr (by norm_num)
theorem Second03Product0 : (word 0 0 0 0 0 0 0 0) + (word 922062500 0 0 0 0 0 0 0) * (word 1103619358 698959514 1616812284 698881590 1321539095 1055837090 1107815094 570944546) = (word 991556043 887094495 1879216751 596705821 1750608657 1862125795 1372279897 1765065340) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1017606024285875000) 991556043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (644484356877625000) 887094495 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1490801976615750000) 1879216751 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (644412506079375000) 596705821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1218541641783437500) 1750608657 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (973547786798125000) 1862125795 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1021474755111375000) 1372279897 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (526446555446125000) 1765065340 2147483647).mpr (by norm_num)
theorem Second03Minus0 : (word 2031251239 1868370460 165466706 1136504205 1891946242 1132468746 1832437603 701098172) - (word 991556043 887094495 1879216751 596705821 1750608657 1862125795 1372279897 1765065340) = (word 1039695196 981275965 433733602 539798384 141337585 1417826598 460157706 1083516479) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1713750045) 433733602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-729657049) 1417826598 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1063967168) 1083516479 2147483647).mpr (by norm_num)
theorem Second03Plus1 : (word 716492755 1544520885 943713665 1352063590 365557674 1729407526 2143407059 189839450) + (word 922062500 0 0 0 0 0 0 0) * (word 36403449 832142439 1882628595 1652529320 1399709478 1086308869 144403646 190288454) = (word 2028203520 591609915 1490143518 1679073387 824469356 404871270 1663889025 678032681) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (33566255910055255) 2028203520 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (767287339204958385) 591609915 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1735901229820901165) 1490143518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1523735317474563590) 1679073387 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1290619620923932674) 824469356 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1001644673251720026) 404871270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (133149188983282059) 1663889025 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (175457847806214450) 678032681 2147483647).mpr (by norm_num)
theorem Second03Product1 : (word 0 0 0 0 0 0 0 0) + (word 922062500 0 0 0 0 0 0 0) * (word 36403449 832142439 1882628595 1652529320 1399709478 1086308869 144403646 190288454) = (word 1311710765 1194572677 546429853 327009797 458911682 822947391 1667965613 488193231) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (33566255193562500) 1311710765 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (767287337660437500) 1194572677 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1735901228877187500) 546429853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1523735316122500000) 327009797 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1290619620558375000) 458911682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1001644671522312500) 822947391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (133149186839875000) 1667965613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (175457847616375000) 488193231 2147483647).mpr (by norm_num)
theorem Second03Minus1 : (word 716492755 1544520885 943713665 1352063590 365557674 1729407526 2143407059 189839450) - (word 1311710765 1194572677 546429853 327009797 458911682 822947391 1667965613 488193231) = (word 1552265637 349948208 397283812 1025053793 2054129639 906460135 475441446 1849129866) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-595218010) 1552265637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-93354008) 2054129639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-298353781) 1849129866 2147483647).mpr (by norm_num)
theorem Second03Evaluation0 : (word 875323635 607981308 2044683457 1733210026 1495071252 847110894 1057233853 318679865) + (word 402890857 0 0 0 0 0 0 0) * (word 2028203520 591609915 1490143518 1679073387 824469356 404871270 1663889025 678032681) = (word 521611371 1917182718 1101102079 1410273161 556473653 1566076000 2007026357 515759139) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (817144655218540275) 521611371 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (238354226272028463) 1917182718 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (600365201064698383) 1101102079 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (676483317587532685) 1410273161 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (332171166904149344) 556473653 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (163118933792089284) 1566076000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (670365676292378278) 2007026357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (273173168240777482) 515759139 2147483647).mpr (by norm_num)
theorem Second03EvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 402890857 0 0 0 0 0 0 0) * (word 2028203520 591609915 1490143518 1679073387 824469356 404871270 1663889025 678032681) = (word 1793771383 1309201410 1203902269 1824546782 1208886048 718965106 949792504 197079274) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (817144654343216640) 1793771383 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (238354225664047155) 1309201410 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (600365199020014926) 1203902269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (676483315854322659) 1824546782 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (332171165409078092) 1208886048 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (163118932944978390) 718965106 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (670365675235144425) 949792504 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (273173167922097617) 197079274 2147483647).mpr (by norm_num)
theorem Second03Evaluation1 : (word 875323635 607981308 2044683457 1733210026 1495071252 847110894 1057233853 318679865) - (word 1793771383 1309201410 1203902269 1824546782 1208886048 718965106 949792504 197079274) = (word 1229035899 1446263545 840781188 2056146891 286185204 128145788 107441349 121600591) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-918447748) 1229035899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-701220102) 1446263545 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-91336756) 2056146891 2147483647).mpr (by norm_num)
theorem Second03Evaluation2 : (word 1039695196 981275965 433733602 539798384 141337585 1417826598 460157706 1083516479) + (word 6960140 0 0 0 0 0 0 0) * (word 1552265637 349948208 397283812 1025053793 2054129639 906460135 475441446 1849129866) = (word 1257314670 664375803 2048986201 98174361 860718314 802807845 330079260 1472621434) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (10803987190404376) 1257314670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2435689501705085) 664375803 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2765151384987282) 2048986201 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7134518446609404) 98174361 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14297030006927045) 860718314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6309090861845498) 802807845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3309139486120146) 330079260 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12870203829057719) 1472621434 2147483647).mpr (by norm_num)
theorem Second03EvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 6960140 0 0 0 0 0 0 0) * (word 1552265637 349948208 397283812 1025053793 2054129639 906460135 475441446 1849129866) = (word 217619474 1830583485 1615252599 1705859624 719380729 1532464894 2017405201 389104955) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (10803986150709180) 217619474 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2435688520429120) 1830583485 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2765150951253680) 1615252599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7134517906811020) 1705859624 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14297029865589460) 719380729 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6309089444018900) 1532464894 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3309139025962440) 2017405201 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12870202745541240) 389104955 2147483647).mpr (by norm_num)
theorem Second03Evaluation3 : (word 1039695196 981275965 433733602 539798384 141337585 1417826598 460157706 1083516479) - (word 217619474 1830583485 1615252599 1705859624 719380729 1532464894 2017405201 389104955) = (word 822075722 1298176127 965964650 981422407 1569440503 2032845351 590236152 694411524) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-849307520) 1298176127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1181518997) 965964650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1166061240) 981422407 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-578043144) 1569440503 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-114638296) 2032845351 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1557247495) 590236152 2147483647).mpr (by norm_num)
theorem Second03Evaluation : AspisV5FriConcreteEncoderCommutation.radix4Evaluate
    (SecondFoldRestoration.x0 ⟨9892,by omega⟩) (SecondFoldRestoration.x1 ⟨9892,by omega⟩)
    (SecondFoldRestoration.x2 ⟨9892,by omega⟩) Second03Coefficients = Second03Leaf := by
  rw [Second03X0,Second03X1,Second03X2]
  unfold Second03Coefficients
  rw [radix4_evaluate_normalized]
  rw [Second03Plus0,Second03Plus1]
  have p0 : (word 922062500 0 0 0 0 0 0 0) * (word 1103619358 698959514 1616812284 698881590 1321539095 1055837090 1107815094 570944546) = (word 991556043 887094495 1879216751 596705821 1750608657 1862125795 1372279897 1765065340) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second03Product0
  have p1 : (word 922062500 0 0 0 0 0 0 0) * (word 36403449 832142439 1882628595 1652529320 1399709478 1086308869 144403646 190288454) = (word 1311710765 1194572677 546429853 327009797 458911682 822947391 1667965613 488193231) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second03Product1
  rw [p0,p1,Second03Minus0,Second03Minus1]
  have ep1 : (word 402890857 0 0 0 0 0 0 0) * (word 2028203520 591609915 1490143518 1679073387 824469356 404871270 1663889025 678032681) = (word 1793771383 1309201410 1203902269 1824546782 1208886048 718965106 949792504 197079274) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second03EvalProduct1
  have ep3 : (word 6960140 0 0 0 0 0 0 0) * (word 1552265637 349948208 397283812 1025053793 2054129639 906460135 475441446 1849129866) = (word 217619474 1830583485 1615252599 1705859624 719380729 1532464894 2017405201 389104955) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second03EvalProduct3
  rw [Second03Evaluation0,Second03Evaluation2,ep1,ep3,Second03Evaluation1,Second03Evaluation3]
  rfl
theorem Second03HornerCell3 : (word 36403449 832142439 1882628595 1652529320 1399709478 1086308869 144403646 190288454) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 0 0 0 0 0 0 0 0) = (word 36403449 832142439 1882628595 1652529320 1399709478 1086308869 144403646 190288454) := by
  rw [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,mul_zero,add_zero]
theorem Second03HornerCell2 : (word 1103619358 698959514 1616812284 698881590 1321539095 1055837090 1107815094 570944546) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 36403449 832142439 1882628595 1652529320 1399709478 1086308869 144403646 190288454) = (word 195909588 30826294 1682622430 1261533879 1203226870 1306178929 1373640015 913422035) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8455244181536016536) 195909588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17608617384973278915) 30826294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1185094699877543211) 1682622430 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8231957831334880933) 1261533879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5826448045236080583) 1203226870 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16805883272388524503) 1306178929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2124355442169181862) 1373640015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7949746196649303738) 913422035 2147483647).mpr (by norm_num)
theorem Second03HornerCell1 : (word 716492755 1544520885 943713665 1352063590 365557674 1729407526 2143407059 189839450) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 195909588 30826294 1682622430 1261533879 1203226870 1306178929 1373640015 913422035) = (word 848884904 1092692079 185869914 1164007771 1039822019 1374558861 36137435 149838681) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10751346374998893108) 848884904 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19058700592628429311) 1092692079 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1001795765315414468) 185869914 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14945687706914380231) 1164007771 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4437608231297775842) 1039822019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18711076759156549679) 1374558861 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1940810873115844465) 36137435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8015238039028017736) 149838681 2147483647).mpr (by norm_num)
theorem Second03HornerCell0 : (word 2031251239 1868370460 165466706 1136504205 1891946242 1132468746 1832437603 701098172) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 848884904 1092692079 185869914 1164007771 1039822019 1374558861 36137435 149838681) = (word 1301268736 973868797 745407954 1794627248 1279816938 771873924 926527610 1844115350) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8539275690131653375) 1301268736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11509020421137337546) 973868797 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2228292590455292305) 745407954 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6871826549821969154) 1794627248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5914548117248550586) 1279816938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7886001846708368055) 771873924 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2689575298875243149) 926527610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7078647283267544879) 1844115350 2147483647).mpr (by norm_num)
def Second03Value : WideExact := (word 1301268736 973868797 745407954 1794627248 1279816938 771873924 926527610 1844115350)
attribute [local irreducible] horner word
def Second03Tail4 : List WideExact := []
theorem Second03Horner4 : horner Opening1Point Second03Tail4 = (word 0 0 0 0 0 0 0 0) := by rw [Second03Tail4,horner,word]; rfl
def Second03Tail3 : List WideExact := (word 36403449 832142439 1882628595 1652529320 1399709478 1086308869 144403646 190288454) :: Second03Tail4
theorem Second03Horner3 : horner Opening1Point Second03Tail3 = (word 36403449 832142439 1882628595 1652529320 1399709478 1086308869 144403646 190288454) := by
  rw [Second03Tail3]
  exact horner_step _ _ _ _ _ Second03Horner4 Second03HornerCell3
def Second03Tail2 : List WideExact := (word 1103619358 698959514 1616812284 698881590 1321539095 1055837090 1107815094 570944546) :: Second03Tail3
theorem Second03Horner2 : horner Opening1Point Second03Tail2 = (word 195909588 30826294 1682622430 1261533879 1203226870 1306178929 1373640015 913422035) := by
  rw [Second03Tail2]
  exact horner_step _ _ _ _ _ Second03Horner3 Second03HornerCell2
def Second03Tail1 : List WideExact := (word 716492755 1544520885 943713665 1352063590 365557674 1729407526 2143407059 189839450) :: Second03Tail2
theorem Second03Horner1 : horner Opening1Point Second03Tail1 = (word 848884904 1092692079 185869914 1164007771 1039822019 1374558861 36137435 149838681) := by
  rw [Second03Tail1]
  exact horner_step _ _ _ _ _ Second03Horner2 Second03HornerCell1
def Second03Tail0 : List WideExact := (word 2031251239 1868370460 165466706 1136504205 1891946242 1132468746 1832437603 701098172) :: Second03Tail1
theorem Second03Horner0 : horner Opening1Point Second03Tail0 = (word 1301268736 973868797 745407954 1794627248 1279816938 771873924 926527610 1844115350) := by
  rw [Second03Tail0]
  exact horner_step _ _ _ _ _ Second03Horner1 Second03HornerCell0
theorem Second03Spine : List.ofFn Second03Coefficients = Second03Tail0 := by rfl
theorem Second03Horner : horner Opening1Point (List.ofFn Second03Coefficients) = Second03Value := by
  rw [Second03Spine,Second03Horner0,Second03Value]
attribute [local irreducible] words
theorem Second03Actual : AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point
    (AspisR1.parentIndex (pinnedQueries ⟨3,by omega⟩)) = Second03Value := by
  have hc := second_channels (words pinnedParsed pinnedQueries).final
    (⟨9892,by omega⟩ : Fin 65536) Second03Coefficients
    (Second03Fibre.trans Second03Evaluation.symm)
  change AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point ⟨9892,by omega⟩ = _
  rw [second_curve_horner _ _ _ _ hc,Second03Horner]
#print axioms Second03Selected
#print axioms Second03Packed
#print axioms Second03Decode
#print axioms Second03Fibre
#print axioms Second03X0
#print axioms Second03X1
#print axioms Second03X2
#print axioms Second03Evaluation
#print axioms Second03Horner
#print axioms Second03Actual
end AspisRefine.PinnedArithmetic
