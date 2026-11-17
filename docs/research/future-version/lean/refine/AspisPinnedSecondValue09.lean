import AspisPinnedSecondGeometry09
import AspisPinnedSecondFoldReconstruction
import AspisPinnedTree2LeafGroup05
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
def Second09Leaf : Fin 4 → WideExact := ![(word 55431649 1642712916 872499695 1826277717 1449925513 988206744 1889609045 1272078374),(word 1593505016 574086420 1899525855 1658306117 1263495728 1010160010 1778233382 557762285),(word 1304561449 1035181428 1179073710 1859813915 34495884 648025009 208565954 1687190930),(word 568000494 535208289 1415406463 58628665 2144036003 7397417 413846292 1102567936)]
def Second09Coefficients : Fin 4 → WideExact := ![(word 880374652 1483668175 804755519 277014780 1222988282 663447295 1609434580 1691770793),(word 1728895424 1002829724 1312965125 178849272 172667784 617214710 1227939686 1373530223),(word 63227374 1025543599 899627514 825663341 1993485840 2105739319 777674639 579880407),(word 1664454320 711390860 1207059887 246673920 864570984 1700350147 403447159 542255975)]
theorem Second09Selected : selectedPosition pinnedQueries 2 63160 = some 9 := by rfl
theorem Second09Packed : packed pinnedParsed pinnedQueries 2 63160 = some (slice proofBytes 18215 128) := by
  exact packed_second_selected pinnedParsed pinnedQueries 63160 9 Second09Selected
theorem Second09Decode : FoldedLeafCodec.decodeFolded (slice proofBytes 18215 128) = some Second09Leaf := by
  rw [leaf2_9Payload]
  apply (FoldedLeafCodec.decodeFolded_eq_some_iff _ _).mpr
  refine ⟨by rfl,?_⟩
  intro j
  fin_cases j
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
theorem Second09Fibre : (fun t => (words pinnedParsed pinnedQueries).final
    (AspisR1.childIndex (⟨63160,by omega⟩ : Fin 65536) t)) = Second09Leaf :=
  selected_final_fibre _ _ _ _ _ Second09Packed Second09Decode
theorem Second09X0 : SecondFoldRestoration.x0 (K := WideExact) ⟨63160,by omega⟩ = (word 157276320 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x0
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨252640,by omega⟩) = _
  rw [SecondGeometry09X0]
  rfl
theorem Second09X1 : SecondFoldRestoration.x1 (K := WideExact) ⟨63160,by omega⟩ = (word 1080532830 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x1
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨252642,by omega⟩) = _
  rw [SecondGeometry09X1]
  rfl
theorem Second09X2 : SecondFoldRestoration.x2 (K := WideExact) ⟨63160,by omega⟩ = (word 2105298037 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x2
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine17X ⟨126320,by omega⟩) = _
  rw [SecondGeometry09X2]
  rfl
theorem Second09Plus0 : (word 880374652 1483668175 804755519 277014780 1222988282 663447295 1609434580 1691770793) + (word 2105298037 0 0 0 0 0 0 0) * (word 63227374 1025543599 899627514 825663341 1993485840 2105739319 777674639 579880407) = (word 1898210156 1108399668 1386012775 1742291917 282968797 999183377 760179390 1988662153) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (133112467247239490) 1898210156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2159074927316283338) 1108399668 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1893984040060145537) 1386012775 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1738267411307176397) 1742291917 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4196881826962284362) 282968797 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4433208855387864098) 999183377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1637236892520818223) 760179390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1220821084243631852) 1988662153 2147483647).mpr (by norm_num)
theorem Second09Product0 : (word 0 0 0 0 0 0 0 0) + (word 2105298037 0 0 0 0 0 0 0) * (word 63227374 1025543599 899627514 825663341 1993485840 2105739319 777674639 579880407) = (word 1017835504 1772215140 581257256 1465277137 1207464162 335736082 1298228457 296891360) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (133112466366864838) 1017835504 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2159074925832615163) 1772215140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1893984039255390018) 581257256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1738267411030161617) 1465277137 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4196881825739296080) 1207464162 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4433208854724416803) 335736082 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1637236890911383643) 1298228457 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1220821082551861059) 296891360 2147483647).mpr (by norm_num)
theorem Second09Minus0 : (word 880374652 1483668175 804755519 277014780 1222988282 663447295 1609434580 1691770793) - (word 1017835504 1772215140 581257256 1465277137 1207464162 335736082 1298228457 296891360) = (word 2010022795 1858936682 223498263 959221290 15524120 327711213 311206123 1394879433) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-137460852) 2010022795 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-288546965) 1858936682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1188262357) 959221290 2147483647).mpr (by norm_num)
theorem Second09Plus1 : (word 1728895424 1002829724 1312965125 178849272 172667784 617214710 1227939686 1373530223) + (word 2105298037 0 0 0 0 0 0 0) * (word 1664454320 711390860 1207059887 246673920 864570984 1700350147 403447159 542255975) = (word 325448878 526905200 385385659 1965597030 63082614 1359066156 1471207849 1826780109) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3504172414301065264) 325448878 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1497689782100571544) 526905200 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2541220811955506944) 385385659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (519322119733944312) 1965597030 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1820179595635026192) 63082614 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3579743827308976149) 1359066156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (849376513103866569) 1471207849 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1141610441092551298) 1826780109 2147483647).mpr (by norm_num)
theorem Second09Product1 : (word 0 0 0 0 0 0 0 0) + (word 2105298037 0 0 0 0 0 0 0) * (word 1664454320 711390860 1207059887 246673920 864570984 1700350147 403447159 542255975) = (word 744037101 1671559123 1219904181 1786747758 2037898477 741851446 243268163 453249886) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3504172412572169840) 744037101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1497689781097741820) 1671559123 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2541220810642541819) 1219904181 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (519322119555095040) 1786747758 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1820179595462358408) 2037898477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3579743826691761439) 741851446 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (849376511875926883) 243268163 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1141610439719021075) 453249886 2147483647).mpr (by norm_num)
theorem Second09Minus1 : (word 1728895424 1002829724 1312965125 178849272 172667784 617214710 1227939686 1373530223) - (word 744037101 1671559123 1219904181 1786747758 2037898477 741851446 243268163 453249886) = (word 984858323 1478754248 93060944 539585161 282252954 2022846911 984671523 920280337) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-668729399) 1478754248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1607898486) 539585161 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1865230693) 282252954 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-124636736) 2022846911 2147483647).mpr (by norm_num)
theorem Second09Evaluation0 : (word 1898210156 1108399668 1386012775 1742291917 282968797 999183377 760179390 1988662153) + (word 157276320 0 0 0 0 0 0 0) * (word 325448878 526905200 385385659 1965597030 63082614 1359066156 1471207849 1826780109) = (word 55431649 1642712916 872499695 1826277717 1449925513 988206744 1889609045 1272078374) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (51185403778179116) 55431649 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (82869711953263668) 1642712916 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (60612039614307655) 872499695 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (309141869223621517) 1826277717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9921401668869277) 1449925513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (213748924651409297) 988206744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (231386157206015070) 1889609045 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (287309254981381033) 1272078374 2147483647).mpr (by norm_num)
theorem Second09EvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 157276320 0 0 0 0 0 0 0) * (word 325448878 526905200 385385659 1965597030 63082614 1359066156 1471207849 1826780109) = (word 304705140 534313248 1633970567 83985800 1166956716 2136507014 1129429655 1430899868) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (51185401879968960) 304705140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (82869710844864000) 534313248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (60612038228294880) 1633970567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (309141867481329600) 83985800 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9921401385900480) 1166956716 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (213748923652225920) 2136507014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (231386156445835680) 1129429655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (287309252992718880) 1430899868 2147483647).mpr (by norm_num)
theorem Second09Evaluation1 : (word 1898210156 1108399668 1386012775 1742291917 282968797 999183377 760179390 1988662153) - (word 304705140 534313248 1633970567 83985800 1166956716 2136507014 1129429655 1430899868) = (word 1593505016 574086420 1899525855 1658306117 1263495728 1010160010 1778233382 557762285) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-247957792) 1899525855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-883987919) 1263495728 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1137323637) 1010160010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-369250265) 1778233382 2147483647).mpr (by norm_num)
theorem Second09Evaluation2 : (word 2010022795 1858936682 223498263 959221290 15524120 327711213 311206123 1394879433) + (word 1080532830 0 0 0 0 0 0 0) * (word 984858323 1478754248 93060944 539585161 282252954 2022846911 984671523 920280337) = (word 1304561449 1035181428 1179073710 1859813915 34495884 648025009 208565954 1687190930) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1064171752910266885) 1304561449 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1597842514324898522) 1035181428 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (100555405406289783) 1179073710 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (583039482000556920) 1859813915 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (304983583177003940) 34495884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2185752497727299343) 648025009 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1063969907678806213) 208565954 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (994393118326843143) 1687190930 2147483647).mpr (by norm_num)
theorem Second09EvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 1080532830 0 0 0 0 0 0 0) * (word 984858323 1478754248 93060944 539585161 282252954 2022846911 984671523 920280337) = (word 1442022301 1323728393 955575447 900592625 18971764 320313796 2044843478 292311497) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1064171750900244090) 1442022301 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1597842512465961840) 1323728393 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (100555405182791520) 955575447 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (583039481041335630) 900592625 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (304983583161479820) 18971764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2185752497399588130) 320313796 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1063969907367600090) 2044843478 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (994393116931963710) 292311497 2147483647).mpr (by norm_num)
theorem Second09Evaluation3 : (word 2010022795 1858936682 223498263 959221290 15524120 327711213 311206123 1394879433) - (word 1442022301 1323728393 955575447 900592625 18971764 320313796 2044843478 292311497) = (word 568000494 535208289 1415406463 58628665 2144036003 7397417 413846292 1102567936) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-732077184) 1415406463 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3447644) 2144036003 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1733637355) 413846292 2147483647).mpr (by norm_num)
theorem Second09Evaluation : AspisV5FriConcreteEncoderCommutation.radix4Evaluate
    (SecondFoldRestoration.x0 ⟨63160,by omega⟩) (SecondFoldRestoration.x1 ⟨63160,by omega⟩)
    (SecondFoldRestoration.x2 ⟨63160,by omega⟩) Second09Coefficients = Second09Leaf := by
  rw [Second09X0,Second09X1,Second09X2]
  unfold Second09Coefficients
  rw [radix4_evaluate_normalized]
  rw [Second09Plus0,Second09Plus1]
  have p0 : (word 2105298037 0 0 0 0 0 0 0) * (word 63227374 1025543599 899627514 825663341 1993485840 2105739319 777674639 579880407) = (word 1017835504 1772215140 581257256 1465277137 1207464162 335736082 1298228457 296891360) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second09Product0
  have p1 : (word 2105298037 0 0 0 0 0 0 0) * (word 1664454320 711390860 1207059887 246673920 864570984 1700350147 403447159 542255975) = (word 744037101 1671559123 1219904181 1786747758 2037898477 741851446 243268163 453249886) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second09Product1
  rw [p0,p1,Second09Minus0,Second09Minus1]
  have ep1 : (word 157276320 0 0 0 0 0 0 0) * (word 325448878 526905200 385385659 1965597030 63082614 1359066156 1471207849 1826780109) = (word 304705140 534313248 1633970567 83985800 1166956716 2136507014 1129429655 1430899868) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second09EvalProduct1
  have ep3 : (word 1080532830 0 0 0 0 0 0 0) * (word 984858323 1478754248 93060944 539585161 282252954 2022846911 984671523 920280337) = (word 1442022301 1323728393 955575447 900592625 18971764 320313796 2044843478 292311497) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second09EvalProduct3
  rw [Second09Evaluation0,Second09Evaluation2,ep1,ep3,Second09Evaluation1,Second09Evaluation3]
  rfl
theorem Second09HornerCell3 : (word 1664454320 711390860 1207059887 246673920 864570984 1700350147 403447159 542255975) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 0 0 0 0 0 0 0 0) = (word 1664454320 711390860 1207059887 246673920 864570984 1700350147 403447159 542255975) := by
  rw [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,mul_zero,add_zero]
theorem Second09HornerCell2 : (word 63227374 1025543599 899627514 825663341 1993485840 2105739319 777674639 579880407) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1664454320 711390860 1207059887 246673920 864570984 1700350147 403447159 542255975) = (word 819008918 1401365285 163652787 1062462839 459199942 299517320 1575590314 557490867) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7277290808589592458) 819008918 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14132477674140325888) 1401365285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1314790894855042200) 163652787 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8570261637401183835) 1062462839 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (661619109141790624) 459199942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14950754109599434296) 299517320 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1690185939478911834) 1575590314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9628291084907807548) 557490867 2147483647).mpr (by norm_num)
theorem Second09HornerCell1 : (word 1728895424 1002829724 1312965125 178849272 172667784 617214710 1227939686 1373530223) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 819008918 1401365285 163652787 1062462839 459199942 299517320 1575590314 557490867) = (word 1322784677 1354110632 1298490415 1410716724 1153888592 1142371692 758818053 897395305) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4181071425829575611) 1322784677 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12633397624491238973) 1354110632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1676216001430315179) 1298490415 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14584918612755464137) 1410716724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6963198686108356110) 1153888592 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9915229799488635770) 1142371692 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (254174814450524090) 758818053 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7290581709003847560) 897395305 2147483647).mpr (by norm_num)
theorem Second09HornerCell0 : (word 880374652 1483668175 804755519 277014780 1222988282 663447295 1609434580 1691770793) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1322784677 1354110632 1298490415 1410716724 1153888592 1142371692 758818053 897395305) = (word 1956344604 747442863 921946222 1433925204 859222483 1316046851 655671270 141447514) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8755409063017291922) 1956344604 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18293802385061693947) 747442863 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2857589578992964199) 921946222 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13476405659631900474) 1433925204 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7049941115035481596) 859222483 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17334035192235658666) 1316046851 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-333346408330079876) 655671270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11763485350447397412) 141447514 2147483647).mpr (by norm_num)
def Second09Value : WideExact := (word 1956344604 747442863 921946222 1433925204 859222483 1316046851 655671270 141447514)
attribute [local irreducible] horner word
def Second09Tail4 : List WideExact := []
theorem Second09Horner4 : horner Opening1Point Second09Tail4 = (word 0 0 0 0 0 0 0 0) := by rw [Second09Tail4,horner,word]; rfl
def Second09Tail3 : List WideExact := (word 1664454320 711390860 1207059887 246673920 864570984 1700350147 403447159 542255975) :: Second09Tail4
theorem Second09Horner3 : horner Opening1Point Second09Tail3 = (word 1664454320 711390860 1207059887 246673920 864570984 1700350147 403447159 542255975) := by
  rw [Second09Tail3]
  exact horner_step _ _ _ _ _ Second09Horner4 Second09HornerCell3
def Second09Tail2 : List WideExact := (word 63227374 1025543599 899627514 825663341 1993485840 2105739319 777674639 579880407) :: Second09Tail3
theorem Second09Horner2 : horner Opening1Point Second09Tail2 = (word 819008918 1401365285 163652787 1062462839 459199942 299517320 1575590314 557490867) := by
  rw [Second09Tail2]
  exact horner_step _ _ _ _ _ Second09Horner3 Second09HornerCell2
def Second09Tail1 : List WideExact := (word 1728895424 1002829724 1312965125 178849272 172667784 617214710 1227939686 1373530223) :: Second09Tail2
theorem Second09Horner1 : horner Opening1Point Second09Tail1 = (word 1322784677 1354110632 1298490415 1410716724 1153888592 1142371692 758818053 897395305) := by
  rw [Second09Tail1]
  exact horner_step _ _ _ _ _ Second09Horner2 Second09HornerCell1
def Second09Tail0 : List WideExact := (word 880374652 1483668175 804755519 277014780 1222988282 663447295 1609434580 1691770793) :: Second09Tail1
theorem Second09Horner0 : horner Opening1Point Second09Tail0 = (word 1956344604 747442863 921946222 1433925204 859222483 1316046851 655671270 141447514) := by
  rw [Second09Tail0]
  exact horner_step _ _ _ _ _ Second09Horner1 Second09HornerCell0
theorem Second09Spine : List.ofFn Second09Coefficients = Second09Tail0 := by rfl
theorem Second09Horner : horner Opening1Point (List.ofFn Second09Coefficients) = Second09Value := by
  rw [Second09Spine,Second09Horner0,Second09Value]
attribute [local irreducible] words
theorem Second09Actual : AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point
    (AspisR1.parentIndex (pinnedQueries ⟨9,by omega⟩)) = Second09Value := by
  have hc := second_channels (words pinnedParsed pinnedQueries).final
    (⟨63160,by omega⟩ : Fin 65536) Second09Coefficients
    (Second09Fibre.trans Second09Evaluation.symm)
  change AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point ⟨63160,by omega⟩ = _
  rw [second_curve_horner _ _ _ _ hc,Second09Horner]
#print axioms Second09Selected
#print axioms Second09Packed
#print axioms Second09Decode
#print axioms Second09Fibre
#print axioms Second09X0
#print axioms Second09X1
#print axioms Second09X2
#print axioms Second09Evaluation
#print axioms Second09Horner
#print axioms Second09Actual
end AspisRefine.PinnedArithmetic
