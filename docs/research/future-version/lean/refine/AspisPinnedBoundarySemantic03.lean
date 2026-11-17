import AspisPinnedArithmeticSemantic03
import AspisPinnedBoundaryCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
theorem Semantic03Add27 : (word 706136675 419275297 1914141339 808888014 0 0 0 0) + (word 0 0 0 0 0 0 0 0) = (word 706136675 419275297 1914141339 808888014 0 0 0 0) := by
  ext <;> norm_num [word]
theorem Semantic03Add26 : (word 1809846149 1397291878 1443979843 2128625286 0 0 0 0) + (word 706136675 419275297 1914141339 808888014 0 0 0 0) = (word 368499177 1816567175 1210637535 790029653 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2515982824) 368499177 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3358121182) 1210637535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2937513300) 790029653 2147483647).mpr (by norm_num)
theorem Semantic03Add25 : (word 1820834652 1282189164 643001489 991492948 0 0 0 0) + (word 368499177 1816567175 1210637535 790029653 0 0 0 0) = (word 41850182 951272692 1853639024 1781522601 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2189333829) 41850182 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3098756339) 951272692 2147483647).mpr (by norm_num)
theorem Semantic03Add24 : (word 140340672 853675001 356858042 1910324232 0 0 0 0) + (word 41850182 951272692 1853639024 1781522601 0 0 0 0) = (word 182190854 1804947693 63013419 1544363186 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2210497066) 63013419 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3691846833) 1544363186 2147483647).mpr (by norm_num)
theorem Semantic03Add23 : (word 2107130700 744577103 845779937 1511767597 0 0 0 0) + (word 182190854 1804947693 63013419 1544363186 0 0 0 0) = (word 141837907 402041149 908793356 908647136 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2289321554) 141837907 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2549524796) 402041149 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3056130783) 908647136 2147483647).mpr (by norm_num)
theorem Semantic03Add22 : (word 153339275 1694414372 858616371 1170142138 0 0 0 0) + (word 141837907 402041149 908793356 908647136 0 0 0 0) = (word 295177182 2096455521 1767409727 2078789274 0 0 0 0) := by
  ext <;> norm_num [word]
theorem Semantic03Add21 : (word 1944884844 49351087 742651441 102398602 0 0 0 0) + (word 295177182 2096455521 1767409727 2078789274 0 0 0 0) = (word 92578379 2145806608 362577521 33704229 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2240062026) 92578379 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2510061168) 362577521 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2181187876) 33704229 2147483647).mpr (by norm_num)
theorem Semantic03Add20 : (word 233215191 1005887356 1932071117 1311365002 0 0 0 0) + (word 92578379 2145806608 362577521 33704229 0 0 0 0) = (word 325793570 1004210317 147164991 1345069231 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3151693964) 1004210317 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2294648638) 147164991 2147483647).mpr (by norm_num)
theorem Semantic03Add19 : (word 636415052 2094276975 1134485447 230937800 0 0 0 0) + (word 325793570 1004210317 147164991 1345069231 0 0 0 0) = (word 962208622 951003645 1281650438 1576007031 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3098487292) 951003645 2147483647).mpr (by norm_num)
theorem Semantic03Add18 : (word 241535470 758436762 1195113938 543277265 0 0 0 0) + (word 962208622 951003645 1281650438 1576007031 0 0 0 0) = (word 1203744092 1709440407 329280729 2119284296 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2476764376) 329280729 2147483647).mpr (by norm_num)
theorem Semantic03Add17 : (word 209480413 1402296407 1080395064 976070990 0 0 0 0) + (word 1203744092 1709440407 329280729 2119284296 0 0 0 0) = (word 1413224505 964253167 1409675793 947871639 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3111736814) 964253167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3095355286) 947871639 2147483647).mpr (by norm_num)
theorem Semantic03Add16 : (word 1653663929 1432407006 376159084 37634509 0 0 0 0) + (word 1413224505 964253167 1409675793 947871639 0 0 0 0) = (word 919404787 249176526 1785834877 985506148 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3066888434) 919404787 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2396660173) 249176526 2147483647).mpr (by norm_num)
theorem Semantic03Add15 : (word 1236452339 1995019575 641048608 1656603727 0 0 0 0) + (word 919404787 249176526 1785834877 985506148 0 0 0 0) = (word 8373479 96712454 279399838 494626228 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2155857126) 8373479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2244196101) 96712454 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2426883485) 279399838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2642109875) 494626228 2147483647).mpr (by norm_num)
theorem Semantic03Add14 : (word 832905847 1149195743 1264300885 1317681778 0 0 0 0) + (word 8373479 96712454 279399838 494626228 0 0 0 0) = (word 841279326 1245908197 1543700723 1812308006 0 0 0 0) := by
  ext <;> norm_num [word]
theorem Semantic03Add13 : (word 1421675571 299871648 630549961 413710412 0 0 0 0) + (word 841279326 1245908197 1543700723 1812308006 0 0 0 0) = (word 115471250 1545779845 26767037 78534771 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2262954897) 115471250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2174250684) 26767037 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2226018418) 78534771 2147483647).mpr (by norm_num)
theorem Semantic03Add12 : (word 208002207 906677749 1799587976 22131382 0 0 0 0) + (word 115471250 1545779845 26767037 78534771 0 0 0 0) = (word 323473457 304973947 1826355013 100666153 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2452457594) 304973947 2147483647).mpr (by norm_num)
theorem Semantic03Add11 : (word 111906912 2004747913 448932196 1922511118 0 0 0 0) + (word 323473457 304973947 1826355013 100666153 0 0 0 0) = (word 435380369 162238213 127803562 2023177271 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2309721860) 162238213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2275287209) 127803562 2147483647).mpr (by norm_num)
theorem Semantic03Add10 : (word 752708343 489016621 1006432858 902750673 0 0 0 0) + (word 435380369 162238213 127803562 2023177271 0 0 0 0) = (word 1188088712 651254834 1134236420 778444297 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2925927944) 778444297 2147483647).mpr (by norm_num)
theorem Semantic03Add09 : (word 902506901 38046140 1948715536 1845240090 0 0 0 0) + (word 1188088712 651254834 1134236420 778444297 0 0 0 0) = (word 2090595613 689300974 935468309 476200740 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3082951956) 935468309 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2623684387) 476200740 2147483647).mpr (by norm_num)
theorem Semantic03Add08 : (word 1570611207 2082191953 1196261361 2114686043 0 0 0 0) + (word 2090595613 689300974 935468309 476200740 0 0 0 0) = (word 1513723173 624009280 2131729670 443403136 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3661206820) 1513723173 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2771492927) 624009280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2590886783) 443403136 2147483647).mpr (by norm_num)
theorem Semantic03Add07 : (word 636542638 962265025 434282886 2007367434 0 0 0 0) + (word 1513723173 624009280 2131729670 443403136 0 0 0 0) = (word 2782164 1586274305 418528909 303286923 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2150265811) 2782164 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2566012556) 418528909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2450770570) 303286923 2147483647).mpr (by norm_num)
theorem Semantic03Add06 : (word 1641983974 1600710806 1564449812 551931195 0 0 0 0) + (word 2782164 1586274305 418528909 303286923 0 0 0 0) = (word 1644766138 1039501464 1982978721 855218118 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3186985111) 1039501464 2147483647).mpr (by norm_num)
theorem Semantic03Add05 : (word 983028039 2069003245 86781295 1517597475 0 0 0 0) + (word 1644766138 1039501464 1982978721 855218118 0 0 0 0) = (word 480310530 961021062 2069760016 225331946 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2627794177) 480310530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3108504709) 961021062 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2372815593) 225331946 2147483647).mpr (by norm_num)
theorem Semantic03Add04 : (word 1265862292 37142123 1755203666 630915527 0 0 0 0) + (word 480310530 961021062 2069760016 225331946 0 0 0 0) = (word 1746172822 998163185 1677480035 856247473 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3824963682) 1677480035 2147483647).mpr (by norm_num)
theorem Semantic03Add03 : (word 556474353 1675740624 1765174653 489457360 0 0 0 0) + (word 1746172822 998163185 1677480035 856247473 0 0 0 0) = (word 155163528 526420162 1295171041 1345704833 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2302647175) 155163528 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2673903809) 526420162 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3442654688) 1295171041 2147483647).mpr (by norm_num)
theorem Semantic03Add02 : (word 2093294297 1247542528 1252915028 658301505 0 0 0 0) + (word 155163528 526420162 1295171041 1345704833 0 0 0 0) = (word 100974178 1773962690 400602422 2004006338 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2248457825) 100974178 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2548086069) 400602422 2147483647).mpr (by norm_num)
theorem Semantic03Add01 : (word 446105812 1053650729 214437514 2133347894 0 0 0 0) + (word 100974178 1773962690 400602422 2004006338 0 0 0 0) = (word 547079990 680129772 615039936 1989870585 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2827613419) 680129772 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4137354232) 1989870585 2147483647).mpr (by norm_num)
theorem Semantic03Add00 : (word 1024496732 859156057 800323266 1631971321 0 0 0 0) + (word 547079990 680129772 615039936 1989870585 0 0 0 0) = (word 1571576722 1539285829 1415363202 1474358259 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3621841906) 1474358259 2147483647).mpr (by norm_num)
theorem Semantic03BoundaryCell : (word 1024496732 859156057 800323266 1631971321 0 0 0 0) + (word 1571576722 1539285829 1415363202 1474358259 0 0 0 0) = (word 448589807 250958239 68202821 958845933 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2596073454) 448589807 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2398441886) 250958239 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2215686468) 68202821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3106329580) 958845933 2147483647).mpr (by norm_num)
attribute [local irreducible] word
theorem Semantic03Sum28 : Semantic03Tail28.sum = (word 0 0 0 0 0 0 0 0) := by rw [Semantic03Tail28,List.sum_nil,word]; rfl
theorem Semantic03Sum27 : Semantic03Tail27.sum = (word 706136675 419275297 1914141339 808888014 0 0 0 0) := by
  rw [Semantic03Tail27]
  exact sum_step _ _ _ _ Semantic03Sum28 Semantic03Add27
theorem Semantic03Sum26 : Semantic03Tail26.sum = (word 368499177 1816567175 1210637535 790029653 0 0 0 0) := by
  rw [Semantic03Tail26]
  exact sum_step _ _ _ _ Semantic03Sum27 Semantic03Add26
theorem Semantic03Sum25 : Semantic03Tail25.sum = (word 41850182 951272692 1853639024 1781522601 0 0 0 0) := by
  rw [Semantic03Tail25]
  exact sum_step _ _ _ _ Semantic03Sum26 Semantic03Add25
theorem Semantic03Sum24 : Semantic03Tail24.sum = (word 182190854 1804947693 63013419 1544363186 0 0 0 0) := by
  rw [Semantic03Tail24]
  exact sum_step _ _ _ _ Semantic03Sum25 Semantic03Add24
theorem Semantic03Sum23 : Semantic03Tail23.sum = (word 141837907 402041149 908793356 908647136 0 0 0 0) := by
  rw [Semantic03Tail23]
  exact sum_step _ _ _ _ Semantic03Sum24 Semantic03Add23
theorem Semantic03Sum22 : Semantic03Tail22.sum = (word 295177182 2096455521 1767409727 2078789274 0 0 0 0) := by
  rw [Semantic03Tail22]
  exact sum_step _ _ _ _ Semantic03Sum23 Semantic03Add22
theorem Semantic03Sum21 : Semantic03Tail21.sum = (word 92578379 2145806608 362577521 33704229 0 0 0 0) := by
  rw [Semantic03Tail21]
  exact sum_step _ _ _ _ Semantic03Sum22 Semantic03Add21
theorem Semantic03Sum20 : Semantic03Tail20.sum = (word 325793570 1004210317 147164991 1345069231 0 0 0 0) := by
  rw [Semantic03Tail20]
  exact sum_step _ _ _ _ Semantic03Sum21 Semantic03Add20
theorem Semantic03Sum19 : Semantic03Tail19.sum = (word 962208622 951003645 1281650438 1576007031 0 0 0 0) := by
  rw [Semantic03Tail19]
  exact sum_step _ _ _ _ Semantic03Sum20 Semantic03Add19
theorem Semantic03Sum18 : Semantic03Tail18.sum = (word 1203744092 1709440407 329280729 2119284296 0 0 0 0) := by
  rw [Semantic03Tail18]
  exact sum_step _ _ _ _ Semantic03Sum19 Semantic03Add18
theorem Semantic03Sum17 : Semantic03Tail17.sum = (word 1413224505 964253167 1409675793 947871639 0 0 0 0) := by
  rw [Semantic03Tail17]
  exact sum_step _ _ _ _ Semantic03Sum18 Semantic03Add17
theorem Semantic03Sum16 : Semantic03Tail16.sum = (word 919404787 249176526 1785834877 985506148 0 0 0 0) := by
  rw [Semantic03Tail16]
  exact sum_step _ _ _ _ Semantic03Sum17 Semantic03Add16
theorem Semantic03Sum15 : Semantic03Tail15.sum = (word 8373479 96712454 279399838 494626228 0 0 0 0) := by
  rw [Semantic03Tail15]
  exact sum_step _ _ _ _ Semantic03Sum16 Semantic03Add15
theorem Semantic03Sum14 : Semantic03Tail14.sum = (word 841279326 1245908197 1543700723 1812308006 0 0 0 0) := by
  rw [Semantic03Tail14]
  exact sum_step _ _ _ _ Semantic03Sum15 Semantic03Add14
theorem Semantic03Sum13 : Semantic03Tail13.sum = (word 115471250 1545779845 26767037 78534771 0 0 0 0) := by
  rw [Semantic03Tail13]
  exact sum_step _ _ _ _ Semantic03Sum14 Semantic03Add13
theorem Semantic03Sum12 : Semantic03Tail12.sum = (word 323473457 304973947 1826355013 100666153 0 0 0 0) := by
  rw [Semantic03Tail12]
  exact sum_step _ _ _ _ Semantic03Sum13 Semantic03Add12
theorem Semantic03Sum11 : Semantic03Tail11.sum = (word 435380369 162238213 127803562 2023177271 0 0 0 0) := by
  rw [Semantic03Tail11]
  exact sum_step _ _ _ _ Semantic03Sum12 Semantic03Add11
theorem Semantic03Sum10 : Semantic03Tail10.sum = (word 1188088712 651254834 1134236420 778444297 0 0 0 0) := by
  rw [Semantic03Tail10]
  exact sum_step _ _ _ _ Semantic03Sum11 Semantic03Add10
theorem Semantic03Sum9 : Semantic03Tail9.sum = (word 2090595613 689300974 935468309 476200740 0 0 0 0) := by
  rw [Semantic03Tail9]
  exact sum_step _ _ _ _ Semantic03Sum10 Semantic03Add09
theorem Semantic03Sum8 : Semantic03Tail8.sum = (word 1513723173 624009280 2131729670 443403136 0 0 0 0) := by
  rw [Semantic03Tail8]
  exact sum_step _ _ _ _ Semantic03Sum9 Semantic03Add08
theorem Semantic03Sum7 : Semantic03Tail7.sum = (word 2782164 1586274305 418528909 303286923 0 0 0 0) := by
  rw [Semantic03Tail7]
  exact sum_step _ _ _ _ Semantic03Sum8 Semantic03Add07
theorem Semantic03Sum6 : Semantic03Tail6.sum = (word 1644766138 1039501464 1982978721 855218118 0 0 0 0) := by
  rw [Semantic03Tail6]
  exact sum_step _ _ _ _ Semantic03Sum7 Semantic03Add06
theorem Semantic03Sum5 : Semantic03Tail5.sum = (word 480310530 961021062 2069760016 225331946 0 0 0 0) := by
  rw [Semantic03Tail5]
  exact sum_step _ _ _ _ Semantic03Sum6 Semantic03Add05
theorem Semantic03Sum4 : Semantic03Tail4.sum = (word 1746172822 998163185 1677480035 856247473 0 0 0 0) := by
  rw [Semantic03Tail4]
  exact sum_step _ _ _ _ Semantic03Sum5 Semantic03Add04
theorem Semantic03Sum3 : Semantic03Tail3.sum = (word 155163528 526420162 1295171041 1345704833 0 0 0 0) := by
  rw [Semantic03Tail3]
  exact sum_step _ _ _ _ Semantic03Sum4 Semantic03Add03
theorem Semantic03Sum2 : Semantic03Tail2.sum = (word 100974178 1773962690 400602422 2004006338 0 0 0 0) := by
  rw [Semantic03Tail2]
  exact sum_step _ _ _ _ Semantic03Sum3 Semantic03Add02
theorem Semantic03Sum1 : Semantic03Tail1.sum = (word 547079990 680129772 615039936 1989870585 0 0 0 0) := by
  rw [Semantic03Tail1]
  exact sum_step _ _ _ _ Semantic03Sum2 Semantic03Add01
theorem Semantic03Sum0 : Semantic03Tail0.sum = (word 1571576722 1539285829 1415363202 1474358259 0 0 0 0) := by
  rw [Semantic03Tail0]
  exact sum_step _ _ _ _ Semantic03Sum1 Semantic03Add00
theorem Semantic03Boundary : (AspisR1.OpeningPolynomialView.polynomial Semantic03Coefficients).eval 0 +
    (AspisR1.OpeningPolynomialView.polynomial Semantic03Coefficients).eval 1 = (word 448589807 250958239 68202821 958845933 0 0 0 0) := by
  rw [polynomial_zero,polynomial_one,Semantic03Spine,Semantic03Sum0]
  exact Semantic03BoundaryCell
#print axioms Semantic03Boundary
end AspisRefine.PinnedArithmetic
