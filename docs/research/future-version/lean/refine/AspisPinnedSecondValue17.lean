import AspisPinnedSecondGeometry17
import AspisPinnedSecondFoldReconstruction
import AspisPinnedTree2LeafGroup01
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
def Second17Leaf : Fin 4 → WideExact := ![(word 614866616 272028030 2020040194 1489629467 1961906925 236330372 602084860 1529934064),(word 2082912948 853445818 715090065 820961875 66435979 249670604 144318326 292557306),(word 1201297403 1229265722 240019941 1872122372 1595144337 426455124 1088462061 1993089280),(word 1814049183 1788289697 1512601199 1772455516 1141161567 1857052918 827602415 1132004696)]
def Second17Coefficients : Fin 4 → WideExact := ![(word 354539714 498886405 585066938 415050484 1191162202 1766119078 1739358739 163154513),(word 343403352 281641546 892879175 384126591 80771902 518706918 320834027 1595028509),(word 297343247 1072155165 453625378 526504148 1692932112 1117865232 352981321 1207019789),(word 643929527 479515344 605519709 1599757929 965940894 99006204 2009133717 791775352)]
theorem Second17Selected : selectedPosition pinnedQueries 2 14647 = some 17 := by rfl
theorem Second17Packed : packed pinnedParsed pinnedQueries 2 14647 = some (slice proofBytes 24871 128) := by
  exact packed_second_selected pinnedParsed pinnedQueries 14647 17 Second17Selected
theorem Second17Decode : FoldedLeafCodec.decodeFolded (slice proofBytes 24871 128) = some Second17Leaf := by
  rw [leaf2_17Payload]
  apply (FoldedLeafCodec.decodeFolded_eq_some_iff _ _).mpr
  refine ⟨by rfl,?_⟩
  intro j
  fin_cases j
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
theorem Second17Fibre : (fun t => (words pinnedParsed pinnedQueries).final
    (AspisR1.childIndex (⟨14647,by omega⟩ : Fin 65536) t)) = Second17Leaf :=
  selected_final_fibre _ _ _ _ _ Second17Packed Second17Decode
theorem Second17X0 : SecondFoldRestoration.x0 (K := WideExact) ⟨14647,by omega⟩ = (word 1790441707 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x0
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨58588,by omega⟩) = _
  rw [SecondGeometry17X0]
  rfl
theorem Second17X1 : SecondFoldRestoration.x1 (K := WideExact) ⟨14647,by omega⟩ = (word 1705342942 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x1
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨58590,by omega⟩) = _
  rw [SecondGeometry17X1]
  rfl
theorem Second17X2 : SecondFoldRestoration.x2 (K := WideExact) ⟨14647,by omega⟩ = (word 234342612 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x2
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine17X ⟨29294,by omega⟩) = _
  rw [SecondGeometry17X2]
  rfl
theorem Second17Plus0 : (word 354539714 498886405 585066938 415050484 1191162202 1766119078 1739358739 163154513) + (word 234342612 0 0 0 0 0 0 0) * (word 297343247 1072155165 453625378 526504148 1692932112 1117865232 352981321 1207019789) = (word 1348889782 562736924 293823306 1155295671 1014171452 243000488 373201593 911245685) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (69680193517080878) 1348889782 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (251251642334277385) 562736924 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (106303756535074274) 293823306 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (123382357686205060) 1155295671 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (396726134255918746) 1014171452 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (261963460096985062) 243000488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (82718566489709191) 373201593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (282856170253103381) 911245685 2147483647).mpr (by norm_num)
theorem Second17Product0 : (word 0 0 0 0 0 0 0 0) + (word 234342612 0 0 0 0 0 0 0) * (word 297343247 1072155165 453625378 526504148 1692932112 1117865232 352981321 1207019789) = (word 994350068 63850519 1856240015 740245187 1970492897 624365057 781326501 748091172) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (69680193162541164) 994350068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (251251641835390980) 63850519 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (106303755950007336) 1856240015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (123382357271154576) 740245187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (396726133064756544) 1970492897 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (261963458330865984) 624365057 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (82718564750350452) 781326501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (282856170089948868) 748091172 2147483647).mpr (by norm_num)
theorem Second17Minus0 : (word 354539714 498886405 585066938 415050484 1191162202 1766119078 1739358739 163154513) - (word 994350068 63850519 1856240015 740245187 1970492897 624365057 781326501 748091172) = (word 1507673293 435035886 876310570 1822288944 1368152952 1141754021 958032238 1562546988) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-639810354) 1507673293 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1271173077) 876310570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-325194703) 1822288944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-779330695) 1368152952 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-584936659) 1562546988 2147483647).mpr (by norm_num)
theorem Second17Plus1 : (word 343403352 281641546 892879175 384126591 80771902 518706918 320834027 1595028509) + (word 234342612 0 0 0 0 0 0 0) * (word 643929527 479515344 605519709 1599757929 965940894 99006204 2009133717 791775352) = (word 1560286367 2055800825 333030195 506743047 2063927948 448273059 675364906 1872976634) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (150900127644507876) 1560286367 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (112370878488680074) 2055800825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (141899071117419083) 333030195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (374891452033697139) 506743047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (226361112218347030) 2063927948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23201372968271766) 448273059 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (470825643419882831) 675364906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (185546705699927933) 1872976634 2147483647).mpr (by norm_num)
theorem Second17Product1 : (word 0 0 0 0 0 0 0 0) + (word 234342612 0 0 0 0 0 0 0) * (word 643929527 479515344 605519709 1599757929 965940894 99006204 2009133717 791775352) = (word 1216883015 1774159279 1587634667 122616456 1983156046 2077049788 354530879 277948125) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (150900127301104524) 1216883015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (112370878207038528) 1774159279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (141899070224539908) 1587634667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (374891451649570548) 122616456 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (226361112137575128) 1983156046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23201372449564848) 2077049788 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (470825643099048804) 354530879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (185546704104899424) 277948125 2147483647).mpr (by norm_num)
theorem Second17Minus1 : (word 343403352 281641546 892879175 384126591 80771902 518706918 320834027 1595028509) - (word 1216883015 1774159279 1587634667 122616456 1983156046 2077049788 354530879 277948125) = (word 1274003984 654965914 1452728155 261510135 245099503 589140777 2113786795 1317080384) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-873479663) 1274003984 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1492517733) 654965914 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-694755492) 1452728155 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1902384144) 245099503 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1558342870) 589140777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-33696852) 2113786795 2147483647).mpr (by norm_num)
theorem Second17Evaluation0 : (word 1348889782 562736924 293823306 1155295671 1014171452 243000488 373201593 911245685) + (word 1790441707 0 0 0 0 0 0 0) * (word 1560286367 2055800825 333030195 506743047 2063927948 448273059 675364906 1872976634) = (word 614866616 272028030 2020040194 1489629467 1961906925 236330372 602084860 1529934064) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2793601787689198251) 614866616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3680791538927745199) 272028030 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (596271151112166171) 2020040194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (907293887236356900) 1489629467 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3695342679356298688) 1961906925 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (802606781201072201) 236330372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1209201495519736135) 602084860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3353455482661319923) 1529934064 2147483647).mpr (by norm_num)
theorem Second17EvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 1790441707 0 0 0 0 0 0 0) * (word 1560286367 2055800825 333030195 506743047 2063927948 448273059 675364906 1872976634) = (word 1413460481 1856774753 1726216888 334333796 947735473 2140813531 228883267 618688379) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2793601786340308469) 1413460481 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3680791538365008275) 1856774753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (596271150818342865) 1726216888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (907293886081061229) 334333796 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3695342678342127236) 947735473 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (802606780958071713) 2140813531 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1209201495146534542) 228883267 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3353455481750074238) 618688379 2147483647).mpr (by norm_num)
theorem Second17Evaluation1 : (word 1348889782 562736924 293823306 1155295671 1014171452 243000488 373201593 911245685) - (word 1413460481 1856774753 1726216888 334333796 947735473 2140813531 228883267 618688379) = (word 2082912948 853445818 715090065 820961875 66435979 249670604 144318326 292557306) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-64570699) 2082912948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1294037829) 853445818 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1432393582) 715090065 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1897813043) 249670604 2147483647).mpr (by norm_num)
theorem Second17Evaluation2 : (word 1507673293 435035886 876310570 1822288944 1368152952 1141754021 958032238 1562546988) + (word 1705342942 0 0 0 0 0 0 0) * (word 1274003984 654965914 1452728155 261510135 245099503 589140777 2113786795 1317080384) = (word 1201297403 1229265722 240019941 1872122372 1595144337 426455124 1088462061 1993089280) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2172613703701954221) 1201297403 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1116941499125514874) 1229265722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2477399706650242580) 240019941 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (445964464806006114) 1872122372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (417978708896910778) 1595144337 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1004687067043099955) 426455124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3604731392704083128) 1088462061 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2246073738463596716) 1993089280 2147483647).mpr (by norm_num)
theorem Second17EvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 1705342942 0 0 0 0 0 0 0) * (word 1274003984 654965914 1452728155 261510135 245099503 589140777 2113786795 1317080384) = (word 1841107757 794229836 1511193018 49833428 226991385 1432184750 130429823 430542292) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2172613702194280928) 1841107757 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1116941498690478988) 794229836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2477399705773932010) 1511193018 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (445964462983717170) 49833428 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (417978707528757826) 226991385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1004687065901345934) 1432184750 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3604731391746050890) 130429823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2246073736901049728) 430542292 2147483647).mpr (by norm_num)
theorem Second17Evaluation3 : (word 1507673293 435035886 876310570 1822288944 1368152952 1141754021 958032238 1562546988) - (word 1841107757 794229836 1511193018 49833428 226991385 1432184750 130429823 430542292) = (word 1814049183 1788289697 1512601199 1772455516 1141161567 1857052918 827602415 1132004696) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-333434464) 1814049183 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-359193950) 1788289697 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-634882448) 1512601199 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-290430729) 1857052918 2147483647).mpr (by norm_num)
theorem Second17Evaluation : AspisV5FriConcreteEncoderCommutation.radix4Evaluate
    (SecondFoldRestoration.x0 ⟨14647,by omega⟩) (SecondFoldRestoration.x1 ⟨14647,by omega⟩)
    (SecondFoldRestoration.x2 ⟨14647,by omega⟩) Second17Coefficients = Second17Leaf := by
  rw [Second17X0,Second17X1,Second17X2]
  unfold Second17Coefficients
  rw [radix4_evaluate_normalized]
  rw [Second17Plus0,Second17Plus1]
  have p0 : (word 234342612 0 0 0 0 0 0 0) * (word 297343247 1072155165 453625378 526504148 1692932112 1117865232 352981321 1207019789) = (word 994350068 63850519 1856240015 740245187 1970492897 624365057 781326501 748091172) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second17Product0
  have p1 : (word 234342612 0 0 0 0 0 0 0) * (word 643929527 479515344 605519709 1599757929 965940894 99006204 2009133717 791775352) = (word 1216883015 1774159279 1587634667 122616456 1983156046 2077049788 354530879 277948125) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second17Product1
  rw [p0,p1,Second17Minus0,Second17Minus1]
  have ep1 : (word 1790441707 0 0 0 0 0 0 0) * (word 1560286367 2055800825 333030195 506743047 2063927948 448273059 675364906 1872976634) = (word 1413460481 1856774753 1726216888 334333796 947735473 2140813531 228883267 618688379) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second17EvalProduct1
  have ep3 : (word 1705342942 0 0 0 0 0 0 0) * (word 1274003984 654965914 1452728155 261510135 245099503 589140777 2113786795 1317080384) = (word 1841107757 794229836 1511193018 49833428 226991385 1432184750 130429823 430542292) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second17EvalProduct3
  rw [Second17Evaluation0,Second17Evaluation2,ep1,ep3,Second17Evaluation1,Second17Evaluation3]
  rfl
theorem Second17HornerCell3 : (word 643929527 479515344 605519709 1599757929 965940894 99006204 2009133717 791775352) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 0 0 0 0 0 0 0 0) = (word 643929527 479515344 605519709 1599757929 965940894 99006204 2009133717 791775352) := by
  rw [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,mul_zero,add_zero]
theorem Second17HornerCell2 : (word 297343247 1072155165 453625378 526504148 1692932112 1117865232 352981321 1207019789) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 643929527 479515344 605519709 1599757929 965940894 99006204 2009133717 791775352) = (word 1082736352 750345268 488171662 471755127 1817594256 1689883552 177295627 1925618655) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4330399098055518988) 1082736352 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16435149812502796502) 750345268 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-230851439990065951) 488171662 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18232739329381171664) 471755127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7654125465530523984) 1817594256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13265899099376693690) 1689883552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2760402695091354058) 177295627 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7305808036956715127) 1925618655 2147483647).mpr (by norm_num)
theorem Second17HornerCell1 : (word 343403352 281641546 892879175 384126591 80771902 518706918 320834027 1595028509) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1082736352 750345268 488171662 471755127 1817594256 1689883552 177295627 1925618655) = (word 1847444051 325913707 1816617645 844666430 207393916 1589098290 1824410427 956026904) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12859111256534598284) 1847444051 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17196909313035970711) 325913707 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-10672493471752780999) 1816617645 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10262913259975619524) 844666430 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4156002463059099410) 207393916 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10746906549485984270) 1589098290 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-370923565642818235) 1824410427 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11281336110998690110) 956026904 2147483647).mpr (by norm_num)
theorem Second17HornerCell0 : (word 354539714 498886405 585066938 415050484 1191162202 1766119078 1739358739 163154513) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1847444051 325913707 1816617645 844666430 207393916 1589098290 1824410427 956026904) = (word 1670850582 1010014687 472070420 834994035 11603419 672788693 1068551050 785190699) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9534085443999045506) 1670850582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16557146962884165371) 1010014687 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-470565569117893923) 472070420 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17508435121866282362) 834994035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2839939910024820106) 11603419 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22855879819624261021) 672788693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4713961506584794498) 1068551050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11104512270826651906) 785190699 2147483647).mpr (by norm_num)
def Second17Value : WideExact := (word 1670850582 1010014687 472070420 834994035 11603419 672788693 1068551050 785190699)
attribute [local irreducible] horner word
def Second17Tail4 : List WideExact := []
theorem Second17Horner4 : horner Opening1Point Second17Tail4 = (word 0 0 0 0 0 0 0 0) := by rw [Second17Tail4,horner,word]; rfl
def Second17Tail3 : List WideExact := (word 643929527 479515344 605519709 1599757929 965940894 99006204 2009133717 791775352) :: Second17Tail4
theorem Second17Horner3 : horner Opening1Point Second17Tail3 = (word 643929527 479515344 605519709 1599757929 965940894 99006204 2009133717 791775352) := by
  rw [Second17Tail3]
  exact horner_step _ _ _ _ _ Second17Horner4 Second17HornerCell3
def Second17Tail2 : List WideExact := (word 297343247 1072155165 453625378 526504148 1692932112 1117865232 352981321 1207019789) :: Second17Tail3
theorem Second17Horner2 : horner Opening1Point Second17Tail2 = (word 1082736352 750345268 488171662 471755127 1817594256 1689883552 177295627 1925618655) := by
  rw [Second17Tail2]
  exact horner_step _ _ _ _ _ Second17Horner3 Second17HornerCell2
def Second17Tail1 : List WideExact := (word 343403352 281641546 892879175 384126591 80771902 518706918 320834027 1595028509) :: Second17Tail2
theorem Second17Horner1 : horner Opening1Point Second17Tail1 = (word 1847444051 325913707 1816617645 844666430 207393916 1589098290 1824410427 956026904) := by
  rw [Second17Tail1]
  exact horner_step _ _ _ _ _ Second17Horner2 Second17HornerCell1
def Second17Tail0 : List WideExact := (word 354539714 498886405 585066938 415050484 1191162202 1766119078 1739358739 163154513) :: Second17Tail1
theorem Second17Horner0 : horner Opening1Point Second17Tail0 = (word 1670850582 1010014687 472070420 834994035 11603419 672788693 1068551050 785190699) := by
  rw [Second17Tail0]
  exact horner_step _ _ _ _ _ Second17Horner1 Second17HornerCell0
theorem Second17Spine : List.ofFn Second17Coefficients = Second17Tail0 := by rfl
theorem Second17Horner : horner Opening1Point (List.ofFn Second17Coefficients) = Second17Value := by
  rw [Second17Spine,Second17Horner0,Second17Value]
attribute [local irreducible] words
theorem Second17Actual : AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point
    (AspisR1.parentIndex (pinnedQueries ⟨17,by omega⟩)) = Second17Value := by
  have hc := second_channels (words pinnedParsed pinnedQueries).final
    (⟨14647,by omega⟩ : Fin 65536) Second17Coefficients
    (Second17Fibre.trans Second17Evaluation.symm)
  change AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point ⟨14647,by omega⟩ = _
  rw [second_curve_horner _ _ _ _ hc,Second17Horner]
#print axioms Second17Selected
#print axioms Second17Packed
#print axioms Second17Decode
#print axioms Second17Fibre
#print axioms Second17X0
#print axioms Second17X1
#print axioms Second17X2
#print axioms Second17Evaluation
#print axioms Second17Horner
#print axioms Second17Actual
end AspisRefine.PinnedArithmetic
