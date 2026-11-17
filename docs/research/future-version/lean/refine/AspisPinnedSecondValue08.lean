import AspisPinnedSecondGeometry08
import AspisPinnedSecondFoldReconstruction
import AspisPinnedTree2LeafGroup04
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
def Second08Leaf : Fin 4 → WideExact := ![(word 497070964 1270909130 1493918469 2065091083 1932606819 2062670631 352493878 1025026967),(word 450624363 2092851469 1673492727 935767729 2093607829 2050523019 1538290219 1038500666),(word 513620237 368303539 957573256 667775616 1970551294 771204973 2018351489 562193214),(word 763079716 1432934704 746181863 21129808 818031142 1541782676 1736906508 1821809185)]
def Second08Coefficients : Fin 4 → WideExact := ![(word 556098820 217507887 680920667 922441059 1703699271 1069674413 337768700 1111882508),(word 1360041893 1772669892 1457414552 947416945 2061437602 1021322195 1487057233 1821432602),(word 545280620 1593894620 904427729 80328093 312800692 993709980 191455486 2138716573),(word 468582814 200851864 226249379 1982038437 1487562228 1544314248 2105445916 1488083360)]
theorem Second08Selected : selectedPosition pinnedQueries 2 59117 = some 8 := by rfl
theorem Second08Packed : packed pinnedParsed pinnedQueries 2 59117 = some (slice proofBytes 17383 128) := by
  exact packed_second_selected pinnedParsed pinnedQueries 59117 8 Second08Selected
theorem Second08Decode : FoldedLeafCodec.decodeFolded (slice proofBytes 17383 128) = some Second08Leaf := by
  rw [leaf2_8Payload]
  apply (FoldedLeafCodec.decodeFolded_eq_some_iff _ _).mpr
  refine ⟨by rfl,?_⟩
  intro j
  fin_cases j
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
theorem Second08Fibre : (fun t => (words pinnedParsed pinnedQueries).final
    (AspisR1.childIndex (⟨59117,by omega⟩ : Fin 65536) t)) = Second08Leaf :=
  selected_final_fibre _ _ _ _ _ Second08Packed Second08Decode
theorem Second08X0 : SecondFoldRestoration.x0 (K := WideExact) ⟨59117,by omega⟩ = (word 943621304 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x0
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨236468,by omega⟩) = _
  rw [SecondGeometry08X0]
  rfl
theorem Second08X1 : SecondFoldRestoration.x1 (K := WideExact) ⟨59117,by omega⟩ = (word 1162876499 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x1
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨236470,by omega⟩) = _
  rw [SecondGeometry08X1]
  rfl
theorem Second08X2 : SecondFoldRestoration.x2 (K := WideExact) ⟨59117,by omega⟩ = (word 1296707027 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x2
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine17X ⟨118234,by omega⟩) = _
  rw [SecondGeometry08X2]
  rfl
theorem Second08Plus0 : (word 556098820 217507887 680920667 922441059 1703699271 1069674413 337768700 1111882508) + (word 1296707027 0 0 0 0 0 0 0) * (word 545280620 1593894620 904427729 80328093 312800692 993709980 191455486 2138716573) = (word 1547589487 608138476 1583705598 1500429406 2013107324 2056596825 2019133872 2105505640) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (707069212197015560) 1547589487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2066814354269002627) 608138476 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1172777792288872350) 1583705598 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (104162003581050570) 1500429406 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (405610857070561955) 2013107324 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1288550714935703873) 2056596825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (248261674391668822) 2019133872 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2773288810082340979) 2105505640 2147483647).mpr (by norm_num)
theorem Second08Product0 : (word 0 0 0 0 0 0 0 0) + (word 1296707027 0 0 0 0 0 0 0) * (word 545280620 1593894620 904427729 80328093 312800692 993709980 191455486 2138716573) = (word 991490667 390630589 902784931 577988347 309408053 986922412 1681365172 993623132) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (707069211640916740) 991490667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2066814354051494740) 390630589 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1172777791607951683) 902784931 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (104162002658609511) 577988347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (405610855366862684) 309408053 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1288550713866029460) 986922412 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (248261674053900122) 1681365172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2773288808970458471) 993623132 2147483647).mpr (by norm_num)
theorem Second08Minus0 : (word 556098820 217507887 680920667 922441059 1703699271 1069674413 337768700 1111882508) - (word 991490667 390630589 902784931 577988347 309408053 986922412 1681365172 993623132) = (word 1712091800 1974360945 1925619383 344452712 1394291218 82752001 803887175 118259376) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-435391847) 1712091800 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-173122702) 1974360945 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-221864264) 1925619383 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1343596472) 803887175 2147483647).mpr (by norm_num)
theorem Second08Plus1 : (word 1360041893 1772669892 1457414552 947416945 2061437602 1021322195 1487057233 1821432602) + (word 1296707027 0 0 0 0 0 0 0) * (word 468582814 200851864 226249379 1982038437 1487562228 1544314248 2105445916 1488083360) = (word 990777201 920823963 1873879686 932060736 357489237 1885793097 1389074938 522226370) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (607614629005275871) 990777201 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (260446025207518220) 920823963 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (293379161061100785) 1873879686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2570123169989413744) 932060736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1928932396208813758) 357489237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2002523138299142891) 1885793097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2730146515732708965) 1389074938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1929608151495203322) 522226370 2147483647).mpr (by norm_num)
theorem Second08Product1 : (word 0 0 0 0 0 0 0 0) + (word 1296707027 0 0 0 0 0 0 0) * (word 468582814 200851864 226249379 1982038437 1487562228 1544314248 2105445916 1488083360) = (word 1778218955 1295637718 416465134 2132127438 443535282 864470902 2049501352 848277415) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (607614627645233978) 1778218955 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (260446023434848328) 1295637718 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (293379159603686233) 416465134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2570123169041996799) 2132127438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1928932394147376156) 443535282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2002523137277820696) 864470902 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2730146514245651732) 2049501352 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1929608149673770720) 848277415 2147483647).mpr (by norm_num)
theorem Second08Minus1 : (word 1360041893 1772669892 1457414552 947416945 2061437602 1021322195 1487057233 1821432602) - (word 1778218955 1295637718 416465134 2132127438 443535282 864470902 2049501352 848277415) = (word 1729306585 477032174 1040949418 962773154 1617902320 156851293 1585039528 973155187) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-418177062) 1729306585 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1184710493) 962773154 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-562444119) 1585039528 2147483647).mpr (by norm_num)
theorem Second08Evaluation0 : (word 1547589487 608138476 1583705598 1500429406 2013107324 2056596825 2019133872 2105505640) + (word 943621304 0 0 0 0 0 0 0) * (word 990777201 920823963 1873879686 932060736 357489237 1885793097 1389074938 522226370) = (word 497070964 1270909130 1493918469 2065091083 1932606819 2062670631 352493878 1025026967) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (934918475928679591) 497070964 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (868909109328646228) 1270909130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1768232794426136142) 1493918469 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (879512368611949150) 2065091083 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (337334461997012372) 1932606819 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1779474543321935313) 2062670631 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1310760706368413024) 352493878 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (492783930348092120) 1025026967 2147483647).mpr (by norm_num)
theorem Second08EvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 943621304 0 0 0 0 0 0 0) * (word 990777201 920823963 1873879686 932060736 357489237 1885793097 1389074938 522226370) = (word 1096965124 662770654 2057696518 564661677 2066983142 6073806 480843653 1067004974) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (934918474381090104) 1096965124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (868909108720507752) 662770654 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1768232792842430544) 2057696518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (879512367111519744) 564661677 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (337334459983905048) 2066983142 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1779474541265338488) 6073806 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1310760704349279152) 480843653 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (492783928242586480) 1067004974 2147483647).mpr (by norm_num)
theorem Second08Evaluation1 : (word 1547589487 608138476 1583705598 1500429406 2013107324 2056596825 2019133872 2105505640) - (word 1096965124 662770654 2057696518 564661677 2066983142 6073806 480843653 1067004974) = (word 450624363 2092851469 1673492727 935767729 2093607829 2050523019 1538290219 1038500666) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-54632178) 2092851469 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-473990920) 1673492727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-53875818) 2093607829 2147483647).mpr (by norm_num)
theorem Second08Evaluation2 : (word 1712091800 1974360945 1925619383 344452712 1394291218 82752001 803887175 118259376) + (word 1162876499 0 0 0 0 0 0 0) * (word 1729306585 477032174 1040949418 962773154 1617902320 156851293 1585039528 973155187) = (word 513620237 368303539 957573256 667775616 1970551294 771204973 2018351489 562193214) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2010969988974537715) 513620237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (554729506385839771) 368303539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1210495616765546965) 957573256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1119586274999160558) 667775616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1881420586999868898) 1970551294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (182398682550215208) 771204973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1843205217901139647) 2018351489 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1131659296960509689) 562193214 2147483647).mpr (by norm_num)
theorem Second08EvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 1162876499 0 0 0 0 0 0 0) * (word 1729306585 477032174 1040949418 962773154 1617902320 156851293 1585039528 973155187) = (word 949012084 541426241 1179437520 323322904 576260076 688452972 1214464314 443933838) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2010969987262445915) 949012084 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (554729504411478826) 541426241 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1210495614839927582) 1179437520 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1119586274654707846) 323322904 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1881420585605577680) 576260076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (182398682467463207) 688452972 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1843205217097252472) 1214464314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1131659296842250313) 443933838 2147483647).mpr (by norm_num)
theorem Second08Evaluation3 : (word 1712091800 1974360945 1925619383 344452712 1394291218 82752001 803887175 118259376) - (word 949012084 541426241 1179437520 323322904 576260076 688452972 1214464314 443933838) = (word 763079716 1432934704 746181863 21129808 818031142 1541782676 1736906508 1821809185) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-605700971) 1541782676 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-410577139) 1736906508 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-325674462) 1821809185 2147483647).mpr (by norm_num)
theorem Second08Evaluation : AspisV5FriConcreteEncoderCommutation.radix4Evaluate
    (SecondFoldRestoration.x0 ⟨59117,by omega⟩) (SecondFoldRestoration.x1 ⟨59117,by omega⟩)
    (SecondFoldRestoration.x2 ⟨59117,by omega⟩) Second08Coefficients = Second08Leaf := by
  rw [Second08X0,Second08X1,Second08X2]
  unfold Second08Coefficients
  rw [radix4_evaluate_normalized]
  rw [Second08Plus0,Second08Plus1]
  have p0 : (word 1296707027 0 0 0 0 0 0 0) * (word 545280620 1593894620 904427729 80328093 312800692 993709980 191455486 2138716573) = (word 991490667 390630589 902784931 577988347 309408053 986922412 1681365172 993623132) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second08Product0
  have p1 : (word 1296707027 0 0 0 0 0 0 0) * (word 468582814 200851864 226249379 1982038437 1487562228 1544314248 2105445916 1488083360) = (word 1778218955 1295637718 416465134 2132127438 443535282 864470902 2049501352 848277415) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second08Product1
  rw [p0,p1,Second08Minus0,Second08Minus1]
  have ep1 : (word 943621304 0 0 0 0 0 0 0) * (word 990777201 920823963 1873879686 932060736 357489237 1885793097 1389074938 522226370) = (word 1096965124 662770654 2057696518 564661677 2066983142 6073806 480843653 1067004974) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second08EvalProduct1
  have ep3 : (word 1162876499 0 0 0 0 0 0 0) * (word 1729306585 477032174 1040949418 962773154 1617902320 156851293 1585039528 973155187) = (word 949012084 541426241 1179437520 323322904 576260076 688452972 1214464314 443933838) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second08EvalProduct3
  rw [Second08Evaluation0,Second08Evaluation2,ep1,ep3,Second08Evaluation1,Second08Evaluation3]
  rfl
theorem Second08HornerCell3 : (word 468582814 200851864 226249379 1982038437 1487562228 1544314248 2105445916 1488083360) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 0 0 0 0 0 0 0 0) = (word 468582814 200851864 226249379 1982038437 1487562228 1544314248 2105445916 1488083360) := by
  rw [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,mul_zero,add_zero]
theorem Second08HornerCell2 : (word 545280620 1593894620 904427729 80328093 312800692 993709980 191455486 2138716573) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 468582814 200851864 226249379 1982038437 1487562228 1544314248 2105445916 1488083360) = (word 1794728345 740369963 920365001 923307159 2056763961 1296117105 584564254 1204314801) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-15719772081714817931) 1794728345 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20590672347523948375) 740369963 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6300649298480826854) 920365001 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21912407079558547530) 923307159 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-11349502244726060402) 2056763961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14745789284107291386) 1296117105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1166127672237615165) 584564254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9219691214580910608) 1204314801 2147483647).mpr (by norm_num)
theorem Second08HornerCell1 : (word 1360041893 1772669892 1457414552 947416945 2061437602 1021322195 1487057233 1821432602) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1794728345 740369963 920365001 923307159 2056763961 1296117105 584564254 1204314801) = (word 1498386063 928942717 1266170133 1259725765 1822263947 893730333 1983345363 902193175) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7248323117527990909) 1498386063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20807055724856968343) 928942717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3997928877246695590) 1266170133 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13231701366760865583) 1259725765 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2810726912922422011) 1822263947 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14853814666848537247) 893730333 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2152307004628689713) 1983345363 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12285962509000989815) 902193175 2147483647).mpr (by norm_num)
theorem Second08HornerCell0 : (word 556098820 217507887 680920667 922441059 1703699271 1069674413 337768700 1111882508) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1498386063 928942717 1266170133 1259725765 1822263947 893730333 1983345363 902193175) = (word 570425125 877717184 1681535596 2143976683 599190620 2105302793 1981669021 1469045258) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5242336464582145631) 570425125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25108926422816604066) 877717184 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (277038633528702998) 1681535596 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20727604824759861086) 2143976683 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3554032177591363780) 599190620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19820398854807484296) 2105302793 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4100685790467374749) 1981669021 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12029777672657380331) 1469045258 2147483647).mpr (by norm_num)
def Second08Value : WideExact := (word 570425125 877717184 1681535596 2143976683 599190620 2105302793 1981669021 1469045258)
attribute [local irreducible] horner word
def Second08Tail4 : List WideExact := []
theorem Second08Horner4 : horner Opening1Point Second08Tail4 = (word 0 0 0 0 0 0 0 0) := by rw [Second08Tail4,horner,word]; rfl
def Second08Tail3 : List WideExact := (word 468582814 200851864 226249379 1982038437 1487562228 1544314248 2105445916 1488083360) :: Second08Tail4
theorem Second08Horner3 : horner Opening1Point Second08Tail3 = (word 468582814 200851864 226249379 1982038437 1487562228 1544314248 2105445916 1488083360) := by
  rw [Second08Tail3]
  exact horner_step _ _ _ _ _ Second08Horner4 Second08HornerCell3
def Second08Tail2 : List WideExact := (word 545280620 1593894620 904427729 80328093 312800692 993709980 191455486 2138716573) :: Second08Tail3
theorem Second08Horner2 : horner Opening1Point Second08Tail2 = (word 1794728345 740369963 920365001 923307159 2056763961 1296117105 584564254 1204314801) := by
  rw [Second08Tail2]
  exact horner_step _ _ _ _ _ Second08Horner3 Second08HornerCell2
def Second08Tail1 : List WideExact := (word 1360041893 1772669892 1457414552 947416945 2061437602 1021322195 1487057233 1821432602) :: Second08Tail2
theorem Second08Horner1 : horner Opening1Point Second08Tail1 = (word 1498386063 928942717 1266170133 1259725765 1822263947 893730333 1983345363 902193175) := by
  rw [Second08Tail1]
  exact horner_step _ _ _ _ _ Second08Horner2 Second08HornerCell1
def Second08Tail0 : List WideExact := (word 556098820 217507887 680920667 922441059 1703699271 1069674413 337768700 1111882508) :: Second08Tail1
theorem Second08Horner0 : horner Opening1Point Second08Tail0 = (word 570425125 877717184 1681535596 2143976683 599190620 2105302793 1981669021 1469045258) := by
  rw [Second08Tail0]
  exact horner_step _ _ _ _ _ Second08Horner1 Second08HornerCell0
theorem Second08Spine : List.ofFn Second08Coefficients = Second08Tail0 := by rfl
theorem Second08Horner : horner Opening1Point (List.ofFn Second08Coefficients) = Second08Value := by
  rw [Second08Spine,Second08Horner0,Second08Value]
attribute [local irreducible] words
theorem Second08Actual : AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point
    (AspisR1.parentIndex (pinnedQueries ⟨8,by omega⟩)) = Second08Value := by
  have hc := second_channels (words pinnedParsed pinnedQueries).final
    (⟨59117,by omega⟩ : Fin 65536) Second08Coefficients
    (Second08Fibre.trans Second08Evaluation.symm)
  change AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point ⟨59117,by omega⟩ = _
  rw [second_curve_horner _ _ _ _ hc,Second08Horner]
#print axioms Second08Selected
#print axioms Second08Packed
#print axioms Second08Decode
#print axioms Second08Fibre
#print axioms Second08X0
#print axioms Second08X1
#print axioms Second08X2
#print axioms Second08Evaluation
#print axioms Second08Horner
#print axioms Second08Actual
end AspisRefine.PinnedArithmetic
