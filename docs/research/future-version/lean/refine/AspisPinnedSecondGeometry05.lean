import AspisPinnedSecondGeometry04
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisCircleGroupOrder
theorem CirclePower41 : (g^(41:Nat)).val = (2015439815,1268983748) := by
  exact circle_power_odd 40 1326739366 1694702828 2015439815 1268983748 CirclePower40 (by norm_num) (by norm_num)
theorem CirclePower82 : (g^(82:Nat)).val = (588340926,1971636517) := by
  exact circle_power_even 41 2015439815 1268983748 588340926 1971636517 CirclePower41 (by norm_num) (by norm_num)
theorem CirclePower83 : (g^(83:Nat)).val = (1069733101,25059729) := by
  exact circle_power_odd 82 588340926 1971636517 1069733101 25059729 CirclePower82 (by norm_num) (by norm_num)
theorem CirclePower166 : (g^(166:Nat)).val = (1545644833,1423557268) := by
  exact circle_power_even 83 1069733101 25059729 1545644833 1423557268 CirclePower83 (by norm_num) (by norm_num)
theorem CirclePower167 : (g^(167:Nat)).val = (2122757670,2074642722) := by
  exact circle_power_odd 166 1545644833 1423557268 2122757670 2074642722 CirclePower166 (by norm_num) (by norm_num)
theorem CirclePower334 : (g^(334:Nat)).val = (753378315,1427449060) := by
  exact circle_power_even 167 2122757670 2074642722 753378315 1427449060 CirclePower167 (by norm_num) (by norm_num)
theorem CirclePower668 : (g^(668:Nat)).val = (426899686,373278555) := by
  exact circle_power_even 334 753378315 1427449060 426899686 373278555 CirclePower334 (by norm_num) (by norm_num)
theorem CirclePower669 : (g^(669:Nat)).val = (2026680339,572331800) := by
  exact circle_power_odd 668 426899686 373278555 2026680339 572331800 CirclePower668 (by norm_num) (by norm_num)
theorem CirclePower1338 : (g^(1338:Nat)).val = (851862974,515249009) := by
  exact circle_power_even 669 2026680339 572331800 851862974 515249009 CirclePower669 (by norm_num) (by norm_num)
theorem CirclePower1339 : (g^(1339:Nat)).val = (1331384541,2091418822) := by
  exact circle_power_odd 1338 851862974 515249009 1331384541 2091418822 CirclePower1338 (by norm_num) (by norm_num)
theorem CirclePower2678 : (g^(2678:Nat)).val = (1538764669,1095163615) := by
  exact circle_power_even 1339 1331384541 2091418822 1538764669 1095163615 CirclePower1339 (by norm_num) (by norm_num)
theorem CirclePower5356 : (g^(5356:Nat)).val = (2037690446,776513102) := by
  exact circle_power_even 2678 1538764669 1095163615 2037690446 776513102 CirclePower2678 (by norm_num) (by norm_num)
theorem CirclePower10712 : (g^(10712:Nat)).val = (1588903664,1668699425) := by
  exact circle_power_even 5356 2037690446 776513102 1588903664 1668699425 CirclePower5356 (by norm_num) (by norm_num)
theorem CirclePower10713 : (g^(10713:Nat)).val = (4690555,783232701) := by
  exact circle_power_odd 10712 1588903664 1668699425 4690555 783232701 CirclePower10712 (by norm_num) (by norm_num)
theorem CirclePower21426 : (g^(21426:Nat)).val = (672489019,447787727) := by
  exact circle_power_even 10713 4690555 783232701 672489019 447787727 CirclePower10713 (by norm_num) (by norm_num)
theorem CirclePower42852 : (g^(42852:Nat)).val = (701857821,661637234) := by
  exact circle_power_even 21426 672489019 447787727 701857821 661637234 CirclePower21426 (by norm_num) (by norm_num)
theorem CirclePower85704 : (g^(85704:Nat)).val = (269900528,1665176885) := by
  exact circle_power_even 42852 701857821 661637234 269900528 1665176885 CirclePower42852 (by norm_num) (by norm_num)
theorem CirclePower85705 : (g^(85705:Nat)).val = (1924286346,1717004817) := by
  exact circle_power_odd 85704 269900528 1665176885 1924286346 1717004817 CirclePower85704 (by norm_num) (by norm_num)
theorem CirclePower171410 : (g^(171410:Nat)).val = (1029225538,773886664) := by
  exact circle_power_even 85705 1924286346 1717004817 1029225538 773886664 CirclePower85705 (by norm_num) (by norm_num)
theorem CirclePower342820 : (g^(342820:Nat)).val = (309306349,102264704) := by
  exact circle_power_even 171410 1029225538 773886664 309306349 102264704 CirclePower171410 (by norm_num) (by norm_num)
theorem CirclePower685640 : (g^(685640:Nat)).val = (1313530308,436008026) := by
  exact circle_power_even 342820 309306349 102264704 1313530308 436008026 CirclePower342820 (by norm_num) (by norm_num)
theorem CirclePower1371280 : (g^(1371280:Nat)).val = (1486559754,749670341) := by
  exact circle_power_even 685640 1313530308 436008026 1486559754 749670341 CirclePower685640 (by norm_num) (by norm_num)
theorem CirclePower2742560 : (g^(2742560:Nat)).val = (1345327173,1397505851) := by
  exact circle_power_even 1371280 1486559754 749670341 1345327173 1397505851 CirclePower1371280 (by norm_num) (by norm_num)
theorem CirclePower5485120 : (g^(5485120:Nat)).val = (1514779126,1837060916) := by
  exact circle_power_even 2742560 1345327173 1397505851 1514779126 1837060916 CirclePower2742560 (by norm_num) (by norm_num)
theorem CirclePower10970240 : (g^(10970240:Nat)).val = (1667484199,534966950) := by
  exact circle_power_even 5485120 1514779126 1837060916 1667484199 534966950 CirclePower5485120 (by norm_num) (by norm_num)
theorem CirclePower21940480 : (g^(21940480:Nat)).val = (1643149538,536653236) := by
  exact circle_power_even 10970240 1667484199 534966950 1643149538 536653236 CirclePower10970240 (by norm_num) (by norm_num)
theorem CirclePower43880960 : (g^(43880960:Nat)).val = (1602864384,661559563) := by
  exact circle_power_even 21940480 1643149538 536653236 1602864384 661559563 CirclePower21940480 (by norm_num) (by norm_num)
theorem CirclePower87761920 : (g^(87761920:Nat)).val = (1909467497,1781398348) := by
  exact circle_power_even 43880960 1602864384 661559563 1909467497 1781398348 CirclePower43880960 (by norm_num) (by norm_num)
theorem CirclePower175523840 : (g^(175523840:Nat)).val = (1359696234,76088880) := by
  exact circle_power_even 87761920 1909467497 1781398348 1359696234 76088880 CirclePower87761920 (by norm_num) (by norm_num)
theorem CirclePower169 : (g^(169:Nat)).val = (2036465601,1803091641) := by
  exact circle_power_odd 168 502934906 432562679 2036465601 1803091641 CirclePower168 (by norm_num) (by norm_num)
theorem CirclePower338 : (g^(338:Nat)).val = (1774142499,1307308901) := by
  exact circle_power_even 169 2036465601 1803091641 1774142499 1307308901 CirclePower169 (by norm_num) (by norm_num)
theorem CirclePower339 : (g^(339:Nat)).val = (165449130,1824087556) := by
  exact circle_power_odd 338 1774142499 1307308901 165449130 1824087556 CirclePower338 (by norm_num) (by norm_num)
theorem CirclePower678 : (g^(678:Nat)).val = (2125359533,123864165) := by
  exact circle_power_even 339 165449130 1824087556 2125359533 123864165 CirclePower339 (by norm_num) (by norm_num)
theorem CirclePower679 : (g^(679:Nat)).val = (892422428,1860011126) := by
  exact circle_power_odd 678 2125359533 123864165 892422428 1860011126 CirclePower678 (by norm_num) (by norm_num)
theorem CirclePower1358 : (g^(1358:Nat)).val = (2137505065,55646145) := by
  exact circle_power_even 679 892422428 1860011126 2137505065 55646145 CirclePower679 (by norm_num) (by norm_num)
theorem CirclePower2716 : (g^(2716:Nat)).val = (1596424196,1861542212) := by
  exact circle_power_even 1358 2137505065 55646145 1596424196 1861542212 CirclePower1358 (by norm_num) (by norm_num)
theorem CirclePower2717 : (g^(2717:Nat)).val = (293374287,187365323) := by
  exact circle_power_odd 2716 1596424196 1861542212 293374287 187365323 CirclePower2716 (by norm_num) (by norm_num)
theorem CirclePower5434 : (g^(5434:Nat)).val = (488794120,1735481937) := by
  exact circle_power_even 2717 293374287 187365323 488794120 1735481937 CirclePower2717 (by norm_num) (by norm_num)
theorem CirclePower5435 : (g^(5435:Nat)).val = (1296346875,1573016007) := by
  exact circle_power_odd 5434 488794120 1735481937 1296346875 1573016007 CirclePower5434 (by norm_num) (by norm_num)
theorem CirclePower10870 : (g^(10870:Nat)).val = (858645235,455166317) := by
  exact circle_power_even 5435 1296346875 1573016007 858645235 455166317 CirclePower5435 (by norm_num) (by norm_num)
theorem CirclePower21740 : (g^(21740:Nat)).val = (1915561962,450482957) := by
  exact circle_power_even 10870 858645235 455166317 1915561962 450482957 CirclePower10870 (by norm_num) (by norm_num)
theorem CirclePower43480 : (g^(43480:Nat)).val = (950747606,1794947994) := by
  exact circle_power_even 21740 1915561962 450482957 950747606 1794947994 CirclePower21740 (by norm_num) (by norm_num)
theorem CirclePower43481 : (g^(43481:Nat)).val = (166270138,653325035) := by
  exact circle_power_odd 43480 950747606 1794947994 166270138 653325035 CirclePower43480 (by norm_num) (by norm_num)
theorem CirclePower86962 : (g^(86962:Nat)).val = (571215094,2011392373) := by
  exact circle_power_even 43481 166270138 653325035 571215094 2011392373 CirclePower43481 (by norm_num) (by norm_num)
theorem CirclePower173924 : (g^(173924:Nat)).val = (831310033,1907427277) := by
  exact circle_power_even 86962 571215094 2011392373 831310033 1907427277 CirclePower86962 (by norm_num) (by norm_num)
theorem CirclePower347848 : (g^(347848:Nat)).val = (781926002,427601585) := by
  exact circle_power_even 173924 831310033 1907427277 781926002 427601585 CirclePower173924 (by norm_num) (by norm_num)
theorem CirclePower347849 : (g^(347849:Nat)).val = (1515089999,841335473) := by
  exact circle_power_odd 347848 781926002 427601585 1515089999 841335473 CirclePower347848 (by norm_num) (by norm_num)
theorem CirclePower695698 : (g^(695698:Nat)).val = (1514106050,1548196108) := by
  exact circle_power_even 347849 1515089999 841335473 1514106050 1548196108 CirclePower347849 (by norm_num) (by norm_num)
theorem CirclePower1391396 : (g^(1391396:Nat)).val = (983770820,195967157) := by
  exact circle_power_even 695698 1514106050 1548196108 983770820 195967157 CirclePower695698 (by norm_num) (by norm_num)
theorem CirclePower2782792 : (g^(2782792:Nat)).val = (480698956,1624128343) := by
  exact circle_power_even 1391396 983770820 195967157 480698956 1624128343 CirclePower1391396 (by norm_num) (by norm_num)
theorem CirclePower5565584 : (g^(5565584:Nat)).val = (1376273994,1130594003) := by
  exact circle_power_even 2782792 480698956 1624128343 1376273994 1130594003 CirclePower2782792 (by norm_num) (by norm_num)
theorem CirclePower11131168 : (g^(11131168:Nat)).val = (687755255,1316021997) := by
  exact circle_power_even 5565584 1376273994 1130594003 687755255 1316021997 CirclePower5565584 (by norm_num) (by norm_num)
theorem CirclePower22262336 : (g^(22262336:Nat)).val = (142513953,216933825) := by
  exact circle_power_even 11131168 687755255 1316021997 142513953 216933825 CirclePower11131168 (by norm_num) (by norm_num)
theorem CirclePower44524672 : (g^(44524672:Nat)).val = (1552450733,27443677) := by
  exact circle_power_even 22262336 142513953 216933825 1552450733 27443677 CirclePower22262336 (by norm_num) (by norm_num)
theorem CirclePower89049344 : (g^(89049344:Nat)).val = (787438200,1662214303) := by
  exact circle_power_even 44524672 1552450733 27443677 787438200 1662214303 CirclePower44524672 (by norm_num) (by norm_num)
theorem CirclePower178098688 : (g^(178098688:Nat)).val = (2054996403,1470420716) := by
  exact circle_power_even 89049344 787438200 1662214303 2054996403 1470420716 CirclePower89049344 (by norm_num) (by norm_num)
theorem CirclePower356197376 : (g^(356197376:Nat)).val = (307977214,1760655453) := by
  exact circle_power_even 178098688 2054996403 1470420716 307977214 1760655453 CirclePower178098688 (by norm_num) (by norm_num)
theorem CirclePower712394752 : (g^(712394752:Nat)).val = (76088880,787787413) := by
  exact circle_power_even 356197376 307977214 1760655453 76088880 787787413 CirclePower356197376 (by norm_num) (by norm_num)
theorem CirclePower351047680 : (g^(351047680:Nat)).val = (1084303324,1698805990) := by
  exact circle_power_even 175523840 1359696234 76088880 1084303324 1698805990 CirclePower175523840 (by norm_num) (by norm_num)
theorem SecondGeometry05X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨79656,by omega⟩ = (1359696234 : ZMod P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point AspisCircleGroupOrder.X
  change (g^(175523840:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower175523840
#print axioms SecondGeometry05X0
theorem SecondGeometry05X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨79658,by omega⟩ = (76088880 : ZMod P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point AspisCircleGroupOrder.X
  change (g^(712394752:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower712394752
#print axioms SecondGeometry05X1
theorem SecondGeometry05X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨39828,by omega⟩ = (1084303324 : ZMod P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point AspisCircleGroupOrder.X
  change (g^(351047680:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower351047680
#print axioms SecondGeometry05X2
end AspisRefine.PinnedArithmetic
