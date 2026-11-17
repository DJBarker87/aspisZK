import AspisPinnedSecondGeometry14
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
def Second14Leaf : Fin 4 → WideExact := ![(word 849564279 461335405 1693757287 1871756562 1293440652 279747282 272580620 1075997271),(word 551791379 302325588 260926797 935086569 144283278 362994600 1644812250 2114065889),(word 499196213 1564382105 134122 1420910026 841594226 1219452256 358532461 924746006),(word 1500034734 1568112534 844121774 1502790556 1311613258 1229967278 1805055571 975914911)]
def Second14Coefficients : Fin 4 → WideExact := ![(word 1387017563 974038908 699734995 1969506840 1971474677 773040354 2093987049 1809551931),(word 178850836 1026569159 37559030 2119632766 1126849069 1072311735 1963258477 1153105187),(word 1455074852 33275149 1576800563 204128428 1686360084 1794365042 513254419 1707457555),(word 1369895324 1376390136 1761519368 854581538 1631015837 1459225749 1911876581 934980516)]
theorem Second14Selected : selectedPosition pinnedQueries 2 53728 = some 14 := by rfl
theorem Second14Packed : packed pinnedParsed pinnedQueries 2 53728 = some (slice proofBytes 22375 128) := by
  rw [packed,Second14Selected]
  change some (slice (slice proofBytes 21703 832) 672 128) = _
  rw [slice_slice proofBytes 21703 832 672 128 (by omega)]
theorem Second14Decode : FoldedLeafCodec.decodeFolded (slice proofBytes 22375 128) = some Second14Leaf := by
  rw [leaf2_14Payload]
  apply FoldedLeafCodec.decodeFolded_eq_some_iff.mpr
  refine ⟨by rfl,?_⟩
  intro j
  fin_cases j
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
theorem Second14Fibre : (fun t => (words pinnedParsed pinnedQueries).final
    (AspisR1.childIndex (⟨53728,by omega⟩ : Fin 65536) t)) = Second14Leaf :=
  selected_final_fibre _ _ _ _ _ Second14Packed Second14Decode
theorem Second14X0 : SecondFoldRestoration.x0 (K := WideExact) ⟨53728,by omega⟩ = (word 248380748 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x0
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (_ ⟨214912,by omega⟩) = _
  rw [SecondGeometry14X0]
  rfl
theorem Second14X1 : SecondFoldRestoration.x1 (K := WideExact) ⟨53728,by omega⟩ = (word 1612532951 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x1
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (_ ⟨214914,by omega⟩) = _
  rw [SecondGeometry14X1]
  rfl
theorem Second14X2 : SecondFoldRestoration.x2 (K := WideExact) ⟨53728,by omega⟩ = (word 1880838894 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x2
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (_ ⟨107456,by omega⟩) = _
  rw [SecondGeometry14X2]
  rfl
theorem Second14NegX0 : (word 0 0 0 0 0 0 0 0) - (word 248380748 0 0 0 0 0 0 0) = (word 1899102899 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-248380748) 1899102899 2147483647).mpr (by norm_num)
theorem Second14Negative0 : -(word 248380748 0 0 0 0 0 0 0) = (word 1899102899 0 0 0 0 0 0 0) := by
  simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_sub] using Second14NegX0
theorem Second14NegX1 : (word 0 0 0 0 0 0 0 0) - (word 1612532951 0 0 0 0 0 0 0) = (word 534950696 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1612532951) 534950696 2147483647).mpr (by norm_num)
theorem Second14Negative1 : -(word 1612532951 0 0 0 0 0 0 0) = (word 534950696 0 0 0 0 0 0 0) := by
  simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_sub] using Second14NegX1
theorem Second14Plus0 : (word 1387017563 974038908 699734995 1969506840 1971474677 773040354 2093987049 1809551931) + (word 1880838894 0 0 0 0 0 0 0) * (word 1455074852 33275149 1576800563 204128428 1686360084 1794365042 513254419 1707457555) = (word 700677829 1455572320 977342042 329679742 718861965 321370941 958696435 1595031580) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2736761376709911251) 700677829 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (62585195416884114) 1455572320 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2965707827671232317) 977342042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (383932688722985472) 329679742 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3171771637247781773) 718861965 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3374911561800583902) 321370941 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (965348875866559635) 958696435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3211452581107696101) 1595031580 2147483647).mpr (by norm_num)
theorem Second14Product0 : (word 0 0 0 0 0 0 0 0) + (word 1880838894 0 0 0 0 0 0 0) * (word 1455074852 33275149 1576800563 204128428 1686360084 1794365042 513254419 1707457555) = (word 1461143913 481533412 277607047 507656549 894870935 1695814234 1012193033 1932963296) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2736761375322893688) 1461143913 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (62585194442845206) 481533412 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2965707826971497322) 277607047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (383932686753478632) 507656549 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3171771635276307096) 894870935 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3374911561027543548) 1695814234 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (965348873772572586) 1012193033 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3211452579298144170) 1932963296 2147483647).mpr (by norm_num)
theorem Second14Minus0 : (word 1387017563 974038908 699734995 1969506840 1971474677 773040354 2093987049 1809551931) - (word 1461143913 481533412 277607047 507656549 894870935 1695814234 1012193033 1932963296) = (word 2073357297 492505496 422127948 1461850291 1076603742 1224709767 1081794016 2024072282) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-74126350) 2073357297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-922773880) 1224709767 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-123411365) 2024072282 2147483647).mpr (by norm_num)
theorem Second14Plus1 : (word 178850836 1026569159 37559030 2119632766 1126849069 1072311735 1963258477 1153105187) + (word 1880838894 0 0 0 0 0 0 0) * (word 1369895324 1376390136 1761519368 854581538 1631015837 1459225749 1911876581 934980516) = (word 1882793122 1163858454 709505099 2057960882 873892341 699826007 1329413435 1784435526) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2576552406266782492) 1882793122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2588768102133318743) 1163858454 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3313134139906258022) 709505099 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1607330196884371738) 2057960882 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3067678024086413347) 873892341 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2744568544917793341) 699826007 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3595931836035799891) 1329413435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1758547720778094491) 1784435526 2147483647).mpr (by norm_num)
theorem Second14Product1 : (word 0 0 0 0 0 0 0 0) + (word 1880838894 0 0 0 0 0 0 0) * (word 1369895324 1376390136 1761519368 854581538 1631015837 1459225749 1911876581 934980516) = (word 1703942286 137289295 671946069 2085811763 1894526919 1774997919 1513638605 631330339) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2576552406087931656) 1703942286 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2588768101106749584) 137289295 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3313134139868698992) 671946069 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1607330194764738972) 2085811763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3067678022959564278) 1894526919 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2744568543845481606) 1774997919 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3595931834072541414) 1513638605 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1758547719624989304) 631330339 2147483647).mpr (by norm_num)
theorem Second14Minus1 : (word 178850836 1026569159 37559030 2119632766 1126849069 1072311735 1963258477 1153105187) - (word 1703942286 137289295 671946069 2085811763 1894526919 1774997919 1513638605 631330339) = (word 622392197 889279864 1513096608 33821003 1379805797 1444797463 449619872 521774848) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1525091450) 622392197 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-634387039) 1513096608 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-767677850) 1379805797 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-702686184) 1444797463 2147483647).mpr (by norm_num)
theorem Second14Evaluation0 : (word 700677829 1455572320 977342042 329679742 718861965 321370941 958696435 1595031580) + (word 248380748 0 0 0 0 0 0 0) * (word 1882793122 1163858454 709505099 2057960882 873892341 699826007 1329413435 1784435526) = (word 849564279 461335405 1693757287 1871756562 1293440652 279747282 272580620 1075997271) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (467649564672293085) 849564279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (289080034826215912) 461335405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (176227408176776094) 1693757287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (511157863555579478) 1871756562 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (217058034047913033) 1293440652 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (173823307409884177) 279747282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (330200704345245815) 272580620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (443219432300685028) 1075997271 2147483647).mpr (by norm_num)
theorem Second14Evaluation1 : (word 700677829 1455572320 977342042 329679742 718861965 321370941 958696435 1595031580) + (word 1899102899 0 0 0 0 0 0 0) * (word 1882793122 1163858454 709505099 2057960882 873892341 699826007 1329413435 1784435526) = (word 551791379 302325588 260926797 935086569 144283278 362994600 1644812250 2114065889) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3575617876908138507) 551791379 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2210286965472630466) 302325588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1347423191343524043) 260926797 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3908279477364476660) 935086569 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1659611478925858524) 144283278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1329041599010665234) 362994600 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2524692909336744500) 1644812250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3388826682100221454) 2114065889 2147483647).mpr (by norm_num)
theorem Second14Evaluation2 : (word 2073357297 492505496 422127948 1461850291 1076603742 1224709767 1081794016 2024072282) + (word 1612532951 0 0 0 0 0 0 0) * (word 622392197 889279864 1513096608 33821003 1379805797 1444797463 449619872 521774848) = (word 499196213 1564382105 134122 1420910026 841594226 1219452256 358532461 924746006) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1003627928181140644) 499196213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1433993083853304160) 1564382105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2439918138868458156) 134122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (54537483235220144) 1420910026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2224982314719920689) 841594226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2329783517833413080) 1219452256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (725026860106196288) 358532461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (841379137427088730) 924746006 2147483647).mpr (by norm_num)
theorem Second14Evaluation3 : (word 2073357297 492505496 422127948 1461850291 1076603742 1224709767 1081794016 2024072282) + (word 534950696 0 0 0 0 0 0 0) * (word 622392197 889279864 1513096608 33821003 1379805797 1444797463 449619872 521774848) = (word 1500034734 1568112534 844121774 1502790556 1311613258 1229967278 1805055571 975914911) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (332949141043476409) 1500034734 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (475720882678090840) 1568112534 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (809432083986967116) 844121774 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18092570556118379) 1502790556 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (738128072526588454) 1311613258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (772895409635594015) 1229967278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (240524464543624928) 1805055571 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (279123820116966490) 975914911 2147483647).mpr (by norm_num)
theorem Second14Evaluation : AspisV5FriConcreteEncoderCommutation.radix4Evaluate
    (SecondFoldRestoration.x0 ⟨53728,by omega⟩) (SecondFoldRestoration.x1 ⟨53728,by omega⟩)
    (SecondFoldRestoration.x2 ⟨53728,by omega⟩) Second14Coefficients = Second14Leaf := by
  rw [Second14X0,Second14X1,Second14X2]
  unfold Second14Coefficients
  rw [radix4_evaluate_normalized]
  rw [Second14Plus0,Second14Plus1,Second14Negative0,Second14Negative1]
  have p0 : (word 1880838894 0 0 0 0 0 0 0) * (word 1455074852 33275149 1576800563 204128428 1686360084 1794365042 513254419 1707457555) = (word 1461143913 481533412 277607047 507656549 894870935 1695814234 1012193033 1932963296) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second14Product0
  have p1 : (word 1880838894 0 0 0 0 0 0 0) * (word 1369895324 1376390136 1761519368 854581538 1631015837 1459225749 1911876581 934980516) = (word 1703942286 137289295 671946069 2085811763 1894526919 1774997919 1513638605 631330339) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second14Product1
  rw [p0,p1,Second14Minus0,Second14Minus1,Second14Evaluation0,Second14Evaluation1,Second14Evaluation2,Second14Evaluation3]
  rfl
theorem Second14HornerCell3 : (word 1369895324 1376390136 1761519368 854581538 1631015837 1459225749 1911876581 934980516) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 0 0 0 0 0 0 0 0) = (word 1369895324 1376390136 1761519368 854581538 1631015837 1459225749 1911876581 934980516) := by
  rw [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,mul_zero,add_zero]
theorem Second14HornerCell2 : (word 1455074852 33275149 1576800563 204128428 1686360084 1794365042 513254419 1707457555) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1369895324 1376390136 1761519368 854581538 1631015837 1459225749 1911876581 934980516) = (word 1105636943 340223681 1552897366 484350017 616054096 816088526 1758681124 1537909565) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7910356437544131365) 1105636943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26550446935114457369) 340223681 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-392467733893874691) 1552897366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20116534404271441234) 484350017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1887768513861540803) 616054096 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23112160805963349552) 816088526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3095552442166157069) 1758681124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13164248280769038106) 1537909565 2147483647).mpr (by norm_num)
theorem Second14HornerCell1 : (word 178850836 1026569159 37559030 2119632766 1126849069 1072311735 1963258477 1153105187) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1105636943 340223681 1552897366 484350017 616054096 816088526 1758681124 1537909565) = (word 1270958538 790972330 1290458745 1088799867 1378965351 892604611 1294568802 1707880290) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7203079309510164804) 1270958538 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16619949303730368507) 790972330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3481487303823832322) 1290458745 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16426268786844900251) 1088799867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2371761462562146208) 1378965351 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18567463106881670683) 892604611 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4456008227854464418) 1294568802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9942660910052365450) 1707880290 2147483647).mpr (by norm_num)
theorem Second14HornerCell0 : (word 1387017563 974038908 699734995 1969506840 1971474677 773040354 2093987049 1809551931) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1270958538 790972330 1290458745 1088799867 1378965351 892604611 1294568802 1707880290) = (word 615592895 15809023 665358887 1234114155 520663026 945974853 1130826782 425960655) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8806990150532685436) 615592895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20009371458681837395) 15809023 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5603859516778978499) 665358887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16713911794017999350) 1234114155 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5907095310370529350) 520663026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17724910671267323281) 945974853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2354996451081833095) 1130826782 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12176263103896229693) 425960655 2147483647).mpr (by norm_num)
def Second14Value : WideExact := (word 615592895 15809023 665358887 1234114155 520663026 945974853 1130826782 425960655)
theorem Second14Horner : horner Opening1Point (List.ofFn Second14Coefficients) = Second14Value := by
  have spine : List.ofFn Second14Coefficients = [(word 1387017563 974038908 699734995 1969506840 1971474677 773040354 2093987049 1809551931),(word 178850836 1026569159 37559030 2119632766 1126849069 1072311735 1963258477 1153105187),(word 1455074852 33275149 1576800563 204128428 1686360084 1794365042 513254419 1707457555),(word 1369895324 1376390136 1761519368 854581538 1631015837 1459225749 1911876581 934980516)] := by rfl
  rw [spine]
  rw [horner,horner,horner,horner,horner]
  change (word 1387017563 974038908 699734995 1969506840 1971474677 773040354 2093987049 1809551931)+(word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045)*((word 178850836 1026569159 37559030 2119632766 1126849069 1072311735 1963258477 1153105187)+(word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045)*((word 1455074852 33275149 1576800563 204128428 1686360084 1794365042 513254419 1707457555)+(word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045)*((word 1369895324 1376390136 1761519368 854581538 1631015837 1459225749 1911876581 934980516)+(word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045)*(word 0 0 0 0 0 0 0 0)))) = _
  rw [Second14HornerCell3]
  rw [Second14HornerCell2]
  rw [Second14HornerCell1]
  rw [Second14HornerCell0]
theorem Second14Actual : AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point
    (AspisR1.parentIndex (pinnedQueries ⟨14,by omega⟩)) = Second14Value := by
  have hc := second_channels (words pinnedParsed pinnedQueries).final
    (⟨53728,by omega⟩ : Fin 65536) Second14Coefficients
    (Second14Fibre.trans Second14Evaluation.symm)
  change AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point ⟨53728,by omega⟩ = _
  rw [second_curve_horner _ _ _ _ hc,Second14Horner]
#print axioms Second14Selected
#print axioms Second14Packed
#print axioms Second14Decode
#print axioms Second14Fibre
#print axioms Second14X0
#print axioms Second14X1
#print axioms Second14X2
#print axioms Second14Evaluation
#print axioms Second14Horner
#print axioms Second14Actual
end AspisRefine.PinnedArithmetic
