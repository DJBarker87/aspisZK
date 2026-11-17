import AspisPinnedSecondGeometry04
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisCircleGroupOrder
theorem CirclePower41 : (g^(41:Nat)).val = (2015439815,1268983748) := by
  exact circle_power_odd 40 1326739366 1694702828 2015439815 1268983748 CirclePower40 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2148903219722056712) 2015439815 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1682321205516929874) 1268983748 2147483647).mpr (by norm_num))
theorem CirclePower82 : (g^(82:Nat)).val = (588340926,1971636517) := by
  exact circle_power_even 41 2015439815 1268983748 588340926 1971636517 CirclePower41 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2451677895199106721) 588340926 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5115120740614253240) 1971636517 2147483647).mpr (by norm_num))
theorem CirclePower83 : (g^(83:Nat)).val = (1069733101,25059729) := by
  exact circle_power_odd 82 588340926 1971636517 1069733101 25059729 CirclePower82 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2500058413037858639) 1069733101 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (746023254066041132) 25059729 2147483647).mpr (by norm_num))
theorem CirclePower166 : (g^(166:Nat)).val = (1545644833,1423557268) := by
  exact circle_power_even 83 1069733101 25059729 1545644833 1423557268 CirclePower83 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1143700917357522760) 1545644833 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (53614443226779258) 1423557268 2147483647).mpr (by norm_num))
theorem CirclePower167 : (g^(167:Nat)).val = (2122757670,2074642722) := by
  exact circle_power_odd 166 1545644833 1423557268 2122757670 2074642722 CirclePower166 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1805087443450289898) 2122757670 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1959895925249975095) 2074642722 2147483647).mpr (by norm_num))
theorem CirclePower334 : (g^(334:Nat)).val = (753378315,1427449060) := by
  exact circle_power_even 167 2122757670 2074642722 753378315 1427449060 CirclePower167 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (201957701596259616) 753378315 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (8807927501270355480) 1427449060 2147483647).mpr (by norm_num))
theorem CirclePower668 : (g^(668:Nat)).val = (426899686,373278555) := by
  exact circle_power_even 334 753378315 1427449060 426899686 373278555 CirclePower334 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1470031933382644375) 426899686 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2150818335142267800) 373278555 2147483647).mpr (by norm_num))
theorem CirclePower669 : (g^(669:Nat)).val = (2026680339,572331800) := by
  exact circle_power_odd 668 426899686 373278555 2026680339 572331800 CirclePower668 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-473321620158556393) 2026680339 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (541313849829544688) 572331800 2147483647).mpr (by norm_num))
theorem CirclePower1338 : (g^(1338:Nat)).val = (851862974,515249009) := by
  exact circle_power_even 669 2026680339 572331800 851862974 515249009 CirclePower669 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3779869507197914921) 851862974 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2319867212888960400) 515249009 2147483647).mpr (by norm_num))
theorem CirclePower1339 : (g^(1339:Nat)).val = (1331384541,2091418822) := by
  exact circle_power_odd 1338 851862974 515249009 1331384541 2091418822 CirclePower1338 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-653341833497307459) 1331384541 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1080172323638439620) 2091418822 2147483647).mpr (by norm_num))
theorem CirclePower2678 : (g^(2678:Nat)).val = (1538764669,1095163615) := by
  exact circle_power_even 1339 1331384541 2091418822 1538764669 1095163615 CirclePower1339 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2601447893002087003) 1538764669 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5568965376734461404) 1095163615 2147483647).mpr (by norm_num))
theorem CirclePower5356 : (g^(5356:Nat)).val = (2037690446,776513102) := by
  exact circle_power_even 2678 1538764669 1095163615 2037690446 776513102 CirclePower2678 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1168413362942811336) 2037690446 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3370398155072636870) 776513102 2147483647).mpr (by norm_num))
theorem CirclePower10712 : (g^(10712:Nat)).val = (1588903664,1668699425) := by
  exact circle_power_even 5356 2037690446 776513102 1588903664 1668699425 CirclePower5356 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3549209756142016512) 1588903664 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3164586658278446984) 1668699425 2147483647).mpr (by norm_num))
theorem CirclePower10713 : (g^(10713:Nat)).val = (4690555,783232701) := by
  exact circle_power_odd 10712 1588903664 1668699425 4690555 783232701 CirclePower10712 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2115930596755494447) 4690555 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2014748634897418322) 783232701 2147483647).mpr (by norm_num))
theorem CirclePower21426 : (g^(21426:Nat)).val = (672489019,447787727) := by
  exact circle_power_even 10713 4690555 783232701 672489019 447787727 CirclePower10713 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-613431462609547376) 672489019 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7347592123678110) 447787727 2147483647).mpr (by norm_num))
theorem CirclePower42852 : (g^(42852:Nat)).val = (701857821,661637234) := by
  exact circle_power_even 21426 672489019 447787727 701857821 661637234 CirclePower21426 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (251727632223755832) 701857821 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (602264658500939626) 661637234 2147483647).mpr (by norm_num))
theorem CirclePower85704 : (g^(85704:Nat)).val = (269900528,1665176885) := by
  exact circle_power_even 42852 701857821 661637234 269900528 1665176885 CirclePower42852 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (54840571483697285) 269900528 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (928750534695414228) 1665176885 2147483647).mpr (by norm_num))
theorem CirclePower85705 : (g^(85705:Nat)).val = (1924286346,1717004817) := by
  exact circle_power_odd 85704 269900528 1665176885 1924286346 1717004817 CirclePower85704 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2111463977026510299) 1924286346 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (342237063868296314) 1717004817 2147483647).mpr (by norm_num))
theorem CirclePower171410 : (g^(171410:Nat)).val = (1029225538,773886664) := by
  exact circle_power_even 85705 1924286346 1717004817 1029225538 773886664 CirclePower85705 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (754772399800828227) 1029225538 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6608017850738657364) 773886664 2147483647).mpr (by norm_num))
theorem CirclePower342820 : (g^(342820:Nat)).val = (309306349,102264704) := by
  exact circle_power_even 171410 1029225538 773886664 309306349 102264704 CirclePower171410 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (460404639354340548) 309306349 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1593007836212850464) 102264704 2147483647).mpr (by norm_num))
theorem CirclePower685640 : (g^(685640:Nat)).val = (1313530308,436008026) := by
  exact circle_power_even 342820 309306349 102264704 1313530308 436008026 CirclePower342820 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (85212347847502185) 1313530308 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (63262244451611392) 436008026 2147483647).mpr (by norm_num))
theorem CirclePower1371280 : (g^(1371280:Nat)).val = (1486559754,749670341) := by
  exact circle_power_even 685640 1313530308 436008026 1486559754 749670341 CirclePower685640 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1535258871298158188) 1486559754 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1145419513364504016) 749670341 2147483647).mpr (by norm_num))
theorem CirclePower2742560 : (g^(2742560:Nat)).val = (1345327173,1397505851) := by
  exact circle_power_even 1371280 1486559754 749670341 1345327173 1397505851 CirclePower1371280 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1647854282037484235) 1345327173 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2228859515396112228) 1397505851 2147483647).mpr (by norm_num))
theorem CirclePower5485120 : (g^(5485120:Nat)).val = (1514779126,1837060916) := by
  exact circle_power_even 2742560 1345327173 1397505851 1514779126 1837060916 CirclePower2742560 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-143117401167062272) 1514779126 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3760205191553578446) 1837060916 2147483647).mpr (by norm_num))
theorem CirclePower10970240 : (g^(10970240:Nat)).val = (1667484199,534966950) := by
  exact circle_power_even 5485120 1514779126 1837060916 1667484199 534966950 CirclePower5485120 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1080237008529435180) 1667484199 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5565483057494478832) 534966950 2147483647).mpr (by norm_num))
theorem CirclePower21940480 : (g^(21940480:Nat)).val = (1643149538,536653236) := by
  exact circle_power_even 10970240 1667484199 534966950 1643149538 536653236 CirclePower10970240 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2494313916322369101) 1643149538 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1784097872224446100) 536653236 2147483647).mpr (by norm_num))
theorem CirclePower43880960 : (g^(43880960:Nat)).val = (1602864384,661559563) := by
  exact circle_power_even 21940480 1643149538 536653236 1602864384 661559563 CirclePower21940480 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2411943708520341748) 1602864384 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1763603033599209936) 661559563 2147483647).mpr (by norm_num))
theorem CirclePower87761920 : (g^(87761920:Nat)).val = (1909467497,1781398348) := by
  exact circle_power_even 43880960 1602864384 661559563 1909467497 1781398348 CirclePower43880960 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2131513178098948487) 1909467497 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2120780522854608384) 1781398348 2147483647).mpr (by norm_num))
theorem CirclePower175523840 : (g^(175523840:Nat)).val = (1359696234,76088880) := by
  exact circle_power_even 87761920 1909467497 1781398348 1359696234 76088880 CirclePower87761920 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (472686047842315905) 1359696234 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6803044489430989912) 76088880 2147483647).mpr (by norm_num))
theorem CirclePower169 : (g^(169:Nat)).val = (2036465601,1803091641) := by
  exact circle_power_odd 168 502934906 432562679 2036465601 1803091641 CirclePower168 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-548494590154684005) 2036465601 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (637727407872518996) 1803091641 2147483647).mpr (by norm_num))
theorem CirclePower338 : (g^(338:Nat)).val = (1774142499,1307308901) := by
  exact circle_power_even 169 2036465601 1803091641 1774142499 1307308901 CirclePower169 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (896052678212218320) 1774142499 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7343868204694282482) 1307308901 2147483647).mpr (by norm_num))
theorem CirclePower339 : (g^(339:Nat)).val = (165449130,1824087556) := by
  exact circle_power_odd 338 1774142499 1307308901 165449130 1824087556 CirclePower338 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1657683139232851525) 165449130 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2249633667033383479) 1824087556 2147483647).mpr (by norm_num))
theorem CirclePower678 : (g^(678:Nat)).val = (2125359533,123864165) := by
  exact circle_power_even 339 165449130 1824087556 2125359533 123864165 CirclePower339 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3299921997336296236) 2125359533 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (603587398368052560) 123864165 2147483647).mpr (by norm_num))
theorem CirclePower679 : (g^(679:Nat)).val = (892422428,1860011126) := by
  exact circle_power_odd 678 2125359533 123864165 892422428 1860011126 CirclePower678 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-157061221415303729) 892422428 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2694981016217486989) 1860011126 2147483647).mpr (by norm_num))
theorem CirclePower1358 : (g^(1358:Nat)).val = (2137505065,55646145) := by
  exact circle_power_even 679 892422428 1860011126 2137505065 55646145 CirclePower679 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2663223598846372692) 2137505065 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3319831290343867856) 55646145 2147483647).mpr (by norm_num))
theorem CirclePower2716 : (g^(2716:Nat)).val = (1596424196,1861542212) := by
  exact circle_power_even 1358 2137505065 55646145 1596424196 1861542212 CirclePower1358 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4565831409447293200) 1596424196 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (237887833570448850) 1861542212 2147483647).mpr (by norm_num))
theorem CirclePower2717 : (g^(2717:Nat)).val = (293374287,187365323) := by
  exact circle_power_odd 2716 1596424196 1861542212 293374287 187365323 CirclePower2716 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2360457530636724084) 293374287 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2024284758774353732) 187365323 2147483647).mpr (by norm_num))
theorem CirclePower5434 : (g^(5434:Nat)).val = (488794120,1735481937) := by
  exact circle_power_even 2717 293374287 187365323 488794120 1735481937 CirclePower2717 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (50962708009864040) 488794120 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (109936336087299402) 1735481937 2147483647).mpr (by norm_num))
theorem CirclePower5435 : (g^(5435:Nat)).val = (1296346875,1573016007) := by
  exact circle_power_odd 5434 488794120 1735481937 1296346875 1573016007 CirclePower5434 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2200611613741352911) 1296346875 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (619796726643844634) 1573016007 2147483647).mpr (by norm_num))
theorem CirclePower10870 : (g^(10870:Nat)).val = (858645235,455166317) := by
  exact circle_power_even 5435 1296346875 1573016007 858645235 455166317 CirclePower5435 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-793864137955958424) 858645235 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4078348769998856250) 455166317 2147483647).mpr (by norm_num))
theorem CirclePower21740 : (g^(21740:Nat)).val = (1915561962,450482957) := by
  exact circle_power_even 10870 858645235 455166317 1915561962 450482957 CirclePower10870 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (530095263456860736) 1915561962 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (781652778449098990) 450482957 2147483647).mpr (by norm_num))
theorem CirclePower43480 : (g^(43480:Nat)).val = (950747606,1794947994) := by
  exact circle_power_even 21740 1915561962 450482957 950747606 1794947994 CirclePower21740 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3466442735713825595) 950747606 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1725856033916963268) 1794947994 2147483647).mpr (by norm_num))
theorem CirclePower43481 : (g^(43481:Nat)).val = (166270138,653325035) := by
  exact circle_power_odd 43480 950747606 1794947994 166270138 653325035 CirclePower43480 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2276015276160637850) 166270138 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1205559208686841726) 653325035 2147483647).mpr (by norm_num))
theorem CirclePower86962 : (g^(86962:Nat)).val = (571215094,2011392373) := by
  exact circle_power_even 43481 166270138 653325035 571215094 2011392373 CirclePower43481 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-399187842567212181) 571215094 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (217256887456609660) 2011392373 2147483647).mpr (by norm_num))
theorem CirclePower173924 : (g^(173924:Nat)).val = (831310033,1907427277) := by
  exact circle_power_even 86962 571215094 2011392373 831310033 1907427277 CirclePower86962 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3719412594549142293) 831310033 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2297875366828156124) 1907427277 2147483647).mpr (by norm_num))
theorem CirclePower347848 : (g^(347848:Nat)).val = (781926002,427601585) := by
  exact circle_power_even 173924 831310033 1907427277 781926002 427601585 CirclePower173924 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2947202446077173640) 781926002 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3171326865175940282) 427601585 2147483647).mpr (by norm_num))
theorem CirclePower347849 : (g^(347849:Nat)).val = (1515089999,841335473) := by
  exact circle_power_odd 347848 781926002 427601585 1515089999 841335473 CirclePower347848 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-542203863749687451) 1515089999 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (991491416102324816) 841335473 2147483647).mpr (by norm_num))
theorem CirclePower695698 : (g^(695698:Nat)).val = (1514106050,1548196108) := by
  exact circle_power_even 347849 1515089999 841335473 1514106050 1548196108 CirclePower347849 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1587652326941686272) 1514106050 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2549397921892469054) 1548196108 2147483647).mpr (by norm_num))
theorem CirclePower1391396 : (g^(1391396:Nat)).val = (983770820,195967157) := by
  exact circle_power_even 695698 1514106050 1548196108 983770820 195967157 CirclePower695698 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-104394058179745164) 983770820 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4688266187418506800) 195967157 2147483647).mpr (by norm_num))
theorem CirclePower2782792 : (g^(2782792:Nat)).val = (480698956,1624128343) := by
  exact circle_power_even 1391396 983770820 195967157 480698956 1624128343 CirclePower1391396 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (929401899660809751) 480698956 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (385573541469917480) 1624128343 2147483647).mpr (by norm_num))
theorem CirclePower5565584 : (g^(5565584:Nat)).val = (1376273994,1130594003) := by
  exact circle_power_even 2782792 480698956 1624128343 1376273994 1130594003 CirclePower2782792 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2406721388236435713) 1376273994 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1561433597780219816) 1130594003 2147483647).mpr (by norm_num))
theorem CirclePower11131168 : (g^(11131168:Nat)).val = (687755255,1316021997) := by
  exact circle_power_even 5565584 1376273994 1130594003 687755255 1316021997 CirclePower5565584 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (615887306941148027) 687755255 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3112014248202515964) 1316021997 2147483647).mpr (by norm_num))
theorem CirclePower22262336 : (g^(22262336:Nat)).val = (142513953,216933825) := by
  exact circle_power_even 11131168 687755255 1316021997 142513953 216933825 CirclePower11131168 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1258906605807752984) 142513953 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1810202088264688470) 216933825 2147483647).mpr (by norm_num))
theorem CirclePower44524672 : (g^(44524672:Nat)).val = (1552450733,27443677) := by
  exact circle_power_even 22262336 142513953 216933825 1552450733 27443677 CirclePower22262336 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-26750057629444416) 1552450733 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (61832193880320450) 27443677 2147483647).mpr (by norm_num))
theorem CirclePower89049344 : (g^(89049344:Nat)).val = (787438200,1662214303) := by
  exact circle_power_even 44524672 1552450733 27443677 787438200 1662214303 CirclePower44524672 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2409350122984956960) 787438200 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (85209912949730482) 1662214303 2147483647).mpr (by norm_num))
theorem CirclePower178098688 : (g^(178098688:Nat)).val = (2054996403,1470420716) := by
  exact circle_power_even 89049344 787438200 1662214303 2054996403 1470420716 CirclePower89049344 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2142897470278535809) 2054996403 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2617782077537149200) 1470420716 2147483647).mpr (by norm_num))
theorem CirclePower356197376 : (g^(356197376:Nat)).val = (307977214,1760655453) := by
  exact circle_power_even 178098688 2054996403 1470420716 307977214 1760655453 CirclePower178098688 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2060873134300985753) 307977214 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6043418564553369096) 1760655453 2147483647).mpr (by norm_num))
theorem CirclePower712394752 : (g^(712394752:Nat)).val = (76088880,787787413) := by
  exact circle_power_even 356197376 307977214 1760655453 76088880 787787413 CirclePower356197376 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3005057659835433413) 76088880 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1084483522457695884) 787787413 2147483647).mpr (by norm_num))
theorem CirclePower351047680 : (g^(351047680:Nat)).val = (1084303324,1698805990) := by
  exact circle_power_even 175523840 1359696234 76088880 1084303324 1698805990 CirclePower175523840 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1842984331094128356) 1084303324 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (206915527170555840) 1698805990 2147483647).mpr (by norm_num))
theorem SecondGeometry05X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨79656,by omega⟩ = (1359696234 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(175523840:Int)) = _
  exact circle_nat_coordinate 175523840 _ _ CirclePower175523840
#print axioms SecondGeometry05X0
theorem SecondGeometry05X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨79658,by omega⟩ = (76088880 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(712394752:Int)) = _
  exact circle_nat_coordinate 712394752 _ _ CirclePower712394752
#print axioms SecondGeometry05X1
theorem SecondGeometry05X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨39828,by omega⟩ = (1084303324 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point
  change AspisCircleGroupOrder.X (g^(351047680:Int)) = _
  exact circle_nat_coordinate 351047680 _ _ CirclePower351047680
#print axioms SecondGeometry05X2
end AspisRefine.PinnedArithmetic
