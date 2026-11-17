import AspisPinnedArithmeticSemantic09
import AspisPinnedBoundaryCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
theorem Semantic09Add27 : (word 264061925 263513788 112402697 430847826 0 0 0 0) + (word 0 0 0 0 0 0 0 0) = (word 264061925 263513788 112402697 430847826 0 0 0 0) := by
  ext <;> norm_num [word]
theorem Semantic09Add26 : (word 2095055796 1594110253 654213474 220717353 0 0 0 0) + (word 264061925 263513788 112402697 430847826 0 0 0 0) = (word 211634074 1857624041 766616171 651565179 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2359117721) 211634074 2147483647).mpr (by norm_num)
theorem Semantic09Add25 : (word 626805802 491133046 1094234916 1537105147 0 0 0 0) + (word 211634074 1857624041 766616171 651565179 0 0 0 0) = (word 838439876 201273440 1860851087 41186679 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2348757087) 201273440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2188670326) 41186679 2147483647).mpr (by norm_num)
theorem Semantic09Add24 : (word 1362268913 278465802 1326655420 1280166002 0 0 0 0) + (word 838439876 201273440 1860851087 41186679 0 0 0 0) = (word 53225142 479739242 1040022860 1321352681 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2200708789) 53225142 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3187506507) 1040022860 2147483647).mpr (by norm_num)
theorem Semantic09Add23 : (word 1801359371 1933469572 2078399968 765157258 0 0 0 0) + (word 53225142 479739242 1040022860 1321352681 0 0 0 0) = (word 1854584513 265725167 970939181 2086509939 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2413208814) 265725167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3118422828) 970939181 2147483647).mpr (by norm_num)
theorem Semantic09Add22 : (word 1737251137 2125569277 2063989915 9747542 0 0 0 0) + (word 1854584513 265725167 970939181 2086509939 0 0 0 0) = (word 1444352003 243810797 887445449 2096257481 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3591835650) 1444352003 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2391294444) 243810797 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3034929096) 887445449 2147483647).mpr (by norm_num)
theorem Semantic09Add21 : (word 1448617179 1209755125 1611257347 2007492605 0 0 0 0) + (word 1444352003 243810797 887445449 2096257481 0 0 0 0) = (word 745485535 1453565922 351219149 1956266439 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2892969182) 745485535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2498702796) 351219149 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4103750086) 1956266439 2147483647).mpr (by norm_num)
theorem Semantic09Add20 : (word 1839807800 1488315388 1730653279 751906593 0 0 0 0) + (word 745485535 1453565922 351219149 1956266439 0 0 0 0) = (word 437809688 794397663 2081872428 560689385 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2585293335) 437809688 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2941881310) 794397663 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2708173032) 560689385 2147483647).mpr (by norm_num)
theorem Semantic09Add19 : (word 810663596 332836677 1720465266 689692688 0 0 0 0) + (word 437809688 794397663 2081872428 560689385 0 0 0 0) = (word 1248473284 1127234340 1654854047 1250382073 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3802337694) 1654854047 2147483647).mpr (by norm_num)
theorem Semantic09Add18 : (word 821684225 1511963216 1759576103 1077141523 0 0 0 0) + (word 1248473284 1127234340 1654854047 1250382073 0 0 0 0) = (word 2070157509 491713909 1266946503 180039949 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2639197556) 491713909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3414430150) 1266946503 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2327523596) 180039949 2147483647).mpr (by norm_num)
theorem Semantic09Add17 : (word 259302084 234598335 1513435835 292081983 0 0 0 0) + (word 2070157509 491713909 1266946503 180039949 0 0 0 0) = (word 181975946 726312244 632898691 472121932 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2329459593) 181975946 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2780382338) 632898691 2147483647).mpr (by norm_num)
theorem Semantic09Add16 : (word 1856058109 1844567911 1994533648 442659794 0 0 0 0) + (word 181975946 726312244 632898691 472121932 0 0 0 0) = (word 2038034055 423396508 479948692 914781726 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2570880155) 423396508 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2627432339) 479948692 2147483647).mpr (by norm_num)
theorem Semantic09Add15 : (word 1143743729 436586263 880441910 1054971967 0 0 0 0) + (word 2038034055 423396508 479948692 914781726 0 0 0 0) = (word 1034294137 859982771 1360390602 1969753693 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3181777784) 1034294137 2147483647).mpr (by norm_num)
theorem Semantic09Add14 : (word 149429367 1880575459 645000214 1192864665 0 0 0 0) + (word 1034294137 859982771 1360390602 1969753693 0 0 0 0) = (word 1183723504 593074583 2005390816 1015134711 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2740558230) 593074583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3162618358) 1015134711 2147483647).mpr (by norm_num)
theorem Semantic09Add13 : (word 1384718149 1922906414 276103203 2024609594 0 0 0 0) + (word 1183723504 593074583 2005390816 1015134711 0 0 0 0) = (word 420958006 368497350 134010372 892260658 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2568441653) 420958006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2515980997) 368497350 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2281494019) 134010372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3039744305) 892260658 2147483647).mpr (by norm_num)
theorem Semantic09Add12 : (word 1963944352 884435894 854956785 328348139 0 0 0 0) + (word 420958006 368497350 134010372 892260658 0 0 0 0) = (word 237418711 1252933244 988967157 1220608797 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2384902358) 237418711 2147483647).mpr (by norm_num)
theorem Semantic09Add11 : (word 1780070487 2104498762 765657079 477090098 0 0 0 0) + (word 237418711 1252933244 988967157 1220608797 0 0 0 0) = (word 2017489198 1209948359 1754624236 1697698895 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3357432006) 1209948359 2147483647).mpr (by norm_num)
theorem Semantic09Add10 : (word 481302999 66799110 1410695151 874790533 0 0 0 0) + (word 2017489198 1209948359 1754624236 1697698895 0 0 0 0) = (word 351308550 1276747469 1017835740 425005781 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2498792197) 351308550 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3165319387) 1017835740 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2572489428) 425005781 2147483647).mpr (by norm_num)
theorem Semantic09Add09 : (word 519815647 19799896 1679252480 103075898 0 0 0 0) + (word 351308550 1276747469 1017835740 425005781 0 0 0 0) = (word 871124197 1296547365 549604573 528081679 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2697088220) 549604573 2147483647).mpr (by norm_num)
theorem Semantic09Add08 : (word 722684876 899534393 427594024 1646897494 0 0 0 0) + (word 871124197 1296547365 549604573 528081679 0 0 0 0) = (word 1593809073 48598111 977198597 27495526 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2196081758) 48598111 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2174979173) 27495526 2147483647).mpr (by norm_num)
theorem Semantic09Add07 : (word 1154155408 437245531 566648356 1036816860 0 0 0 0) + (word 1593809073 48598111 977198597 27495526 0 0 0 0) = (word 600480834 485843642 1543846953 1064312386 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2747964481) 600480834 2147483647).mpr (by norm_num)
theorem Semantic09Add06 : (word 2034136131 714899234 1435285979 1026526817 0 0 0 0) + (word 600480834 485843642 1543846953 1064312386 0 0 0 0) = (word 487133318 1200742876 831649285 2090839203 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2634616965) 487133318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2979132932) 831649285 2147483647).mpr (by norm_num)
theorem Semantic09Add05 : (word 1350785350 1817016191 329544235 540156846 0 0 0 0) + (word 487133318 1200742876 831649285 2090839203 0 0 0 0) = (word 1837918668 870275420 1161193520 483512402 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3017759067) 870275420 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2630996049) 483512402 2147483647).mpr (by norm_num)
theorem Semantic09Add04 : (word 1387454838 459938785 1126319639 2127323499 0 0 0 0) + (word 1837918668 870275420 1161193520 483512402 0 0 0 0) = (word 1077889859 1330214205 140029512 463352254 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3225373506) 1077889859 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2287513159) 140029512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2610835901) 463352254 2147483647).mpr (by norm_num)
theorem Semantic09Add03 : (word 651079206 1653479438 1512036478 1215448552 0 0 0 0) + (word 1077889859 1330214205 140029512 463352254 0 0 0 0) = (word 1728969065 836209996 1652065990 1678800806 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2983693643) 836209996 2147483647).mpr (by norm_num)
theorem Semantic09Add02 : (word 161451145 1634716265 246764577 1522595687 0 0 0 0) + (word 1728969065 836209996 1652065990 1678800806 0 0 0 0) = (word 1890420210 323442614 1898830567 1053912846 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2470926261) 323442614 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3201396493) 1053912846 2147483647).mpr (by norm_num)
theorem Semantic09Add01 : (word 1279433088 2019487548 1331002708 232263788 0 0 0 0) + (word 1890420210 323442614 1898830567 1053912846 0 0 0 0) = (word 1022369651 195446515 1082349628 1286176634 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3169853298) 1022369651 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2342930162) 195446515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3229833275) 1082349628 2147483647).mpr (by norm_num)
theorem Semantic09Add00 : (word 1204971861 619811398 1714985798 791751704 0 0 0 0) + (word 1022369651 195446515 1082349628 1286176634 0 0 0 0) = (word 79857865 815257913 649851779 2077928338 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2227341512) 79857865 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2797335426) 649851779 2147483647).mpr (by norm_num)
theorem Semantic09BoundaryCell : (word 1204971861 619811398 1714985798 791751704 0 0 0 0) + (word 79857865 815257913 649851779 2077928338 0 0 0 0) = (word 1284829726 1435069311 217353930 722196395 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2364837577) 217353930 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2869680042) 722196395 2147483647).mpr (by norm_num)
attribute [local irreducible] word
theorem Semantic09Sum28 : Semantic09Tail28.sum = (word 0 0 0 0 0 0 0 0) := by rw [Semantic09Tail28,List.sum_nil,word]; rfl
theorem Semantic09Sum27 : Semantic09Tail27.sum = (word 264061925 263513788 112402697 430847826 0 0 0 0) := by
  rw [Semantic09Tail27]
  exact sum_step _ _ _ _ Semantic09Sum28 Semantic09Add27
theorem Semantic09Sum26 : Semantic09Tail26.sum = (word 211634074 1857624041 766616171 651565179 0 0 0 0) := by
  rw [Semantic09Tail26]
  exact sum_step _ _ _ _ Semantic09Sum27 Semantic09Add26
theorem Semantic09Sum25 : Semantic09Tail25.sum = (word 838439876 201273440 1860851087 41186679 0 0 0 0) := by
  rw [Semantic09Tail25]
  exact sum_step _ _ _ _ Semantic09Sum26 Semantic09Add25
theorem Semantic09Sum24 : Semantic09Tail24.sum = (word 53225142 479739242 1040022860 1321352681 0 0 0 0) := by
  rw [Semantic09Tail24]
  exact sum_step _ _ _ _ Semantic09Sum25 Semantic09Add24
theorem Semantic09Sum23 : Semantic09Tail23.sum = (word 1854584513 265725167 970939181 2086509939 0 0 0 0) := by
  rw [Semantic09Tail23]
  exact sum_step _ _ _ _ Semantic09Sum24 Semantic09Add23
theorem Semantic09Sum22 : Semantic09Tail22.sum = (word 1444352003 243810797 887445449 2096257481 0 0 0 0) := by
  rw [Semantic09Tail22]
  exact sum_step _ _ _ _ Semantic09Sum23 Semantic09Add22
theorem Semantic09Sum21 : Semantic09Tail21.sum = (word 745485535 1453565922 351219149 1956266439 0 0 0 0) := by
  rw [Semantic09Tail21]
  exact sum_step _ _ _ _ Semantic09Sum22 Semantic09Add21
theorem Semantic09Sum20 : Semantic09Tail20.sum = (word 437809688 794397663 2081872428 560689385 0 0 0 0) := by
  rw [Semantic09Tail20]
  exact sum_step _ _ _ _ Semantic09Sum21 Semantic09Add20
theorem Semantic09Sum19 : Semantic09Tail19.sum = (word 1248473284 1127234340 1654854047 1250382073 0 0 0 0) := by
  rw [Semantic09Tail19]
  exact sum_step _ _ _ _ Semantic09Sum20 Semantic09Add19
theorem Semantic09Sum18 : Semantic09Tail18.sum = (word 2070157509 491713909 1266946503 180039949 0 0 0 0) := by
  rw [Semantic09Tail18]
  exact sum_step _ _ _ _ Semantic09Sum19 Semantic09Add18
theorem Semantic09Sum17 : Semantic09Tail17.sum = (word 181975946 726312244 632898691 472121932 0 0 0 0) := by
  rw [Semantic09Tail17]
  exact sum_step _ _ _ _ Semantic09Sum18 Semantic09Add17
theorem Semantic09Sum16 : Semantic09Tail16.sum = (word 2038034055 423396508 479948692 914781726 0 0 0 0) := by
  rw [Semantic09Tail16]
  exact sum_step _ _ _ _ Semantic09Sum17 Semantic09Add16
theorem Semantic09Sum15 : Semantic09Tail15.sum = (word 1034294137 859982771 1360390602 1969753693 0 0 0 0) := by
  rw [Semantic09Tail15]
  exact sum_step _ _ _ _ Semantic09Sum16 Semantic09Add15
theorem Semantic09Sum14 : Semantic09Tail14.sum = (word 1183723504 593074583 2005390816 1015134711 0 0 0 0) := by
  rw [Semantic09Tail14]
  exact sum_step _ _ _ _ Semantic09Sum15 Semantic09Add14
theorem Semantic09Sum13 : Semantic09Tail13.sum = (word 420958006 368497350 134010372 892260658 0 0 0 0) := by
  rw [Semantic09Tail13]
  exact sum_step _ _ _ _ Semantic09Sum14 Semantic09Add13
theorem Semantic09Sum12 : Semantic09Tail12.sum = (word 237418711 1252933244 988967157 1220608797 0 0 0 0) := by
  rw [Semantic09Tail12]
  exact sum_step _ _ _ _ Semantic09Sum13 Semantic09Add12
theorem Semantic09Sum11 : Semantic09Tail11.sum = (word 2017489198 1209948359 1754624236 1697698895 0 0 0 0) := by
  rw [Semantic09Tail11]
  exact sum_step _ _ _ _ Semantic09Sum12 Semantic09Add11
theorem Semantic09Sum10 : Semantic09Tail10.sum = (word 351308550 1276747469 1017835740 425005781 0 0 0 0) := by
  rw [Semantic09Tail10]
  exact sum_step _ _ _ _ Semantic09Sum11 Semantic09Add10
theorem Semantic09Sum9 : Semantic09Tail9.sum = (word 871124197 1296547365 549604573 528081679 0 0 0 0) := by
  rw [Semantic09Tail9]
  exact sum_step _ _ _ _ Semantic09Sum10 Semantic09Add09
theorem Semantic09Sum8 : Semantic09Tail8.sum = (word 1593809073 48598111 977198597 27495526 0 0 0 0) := by
  rw [Semantic09Tail8]
  exact sum_step _ _ _ _ Semantic09Sum9 Semantic09Add08
theorem Semantic09Sum7 : Semantic09Tail7.sum = (word 600480834 485843642 1543846953 1064312386 0 0 0 0) := by
  rw [Semantic09Tail7]
  exact sum_step _ _ _ _ Semantic09Sum8 Semantic09Add07
theorem Semantic09Sum6 : Semantic09Tail6.sum = (word 487133318 1200742876 831649285 2090839203 0 0 0 0) := by
  rw [Semantic09Tail6]
  exact sum_step _ _ _ _ Semantic09Sum7 Semantic09Add06
theorem Semantic09Sum5 : Semantic09Tail5.sum = (word 1837918668 870275420 1161193520 483512402 0 0 0 0) := by
  rw [Semantic09Tail5]
  exact sum_step _ _ _ _ Semantic09Sum6 Semantic09Add05
theorem Semantic09Sum4 : Semantic09Tail4.sum = (word 1077889859 1330214205 140029512 463352254 0 0 0 0) := by
  rw [Semantic09Tail4]
  exact sum_step _ _ _ _ Semantic09Sum5 Semantic09Add04
theorem Semantic09Sum3 : Semantic09Tail3.sum = (word 1728969065 836209996 1652065990 1678800806 0 0 0 0) := by
  rw [Semantic09Tail3]
  exact sum_step _ _ _ _ Semantic09Sum4 Semantic09Add03
theorem Semantic09Sum2 : Semantic09Tail2.sum = (word 1890420210 323442614 1898830567 1053912846 0 0 0 0) := by
  rw [Semantic09Tail2]
  exact sum_step _ _ _ _ Semantic09Sum3 Semantic09Add02
theorem Semantic09Sum1 : Semantic09Tail1.sum = (word 1022369651 195446515 1082349628 1286176634 0 0 0 0) := by
  rw [Semantic09Tail1]
  exact sum_step _ _ _ _ Semantic09Sum2 Semantic09Add01
theorem Semantic09Sum0 : Semantic09Tail0.sum = (word 79857865 815257913 649851779 2077928338 0 0 0 0) := by
  rw [Semantic09Tail0]
  exact sum_step _ _ _ _ Semantic09Sum1 Semantic09Add00
theorem Semantic09Boundary : (AspisR1.OpeningPolynomialView.polynomial Semantic09Coefficients).eval 0 +
    (AspisR1.OpeningPolynomialView.polynomial Semantic09Coefficients).eval 1 = (word 1284829726 1435069311 217353930 722196395 0 0 0 0) := by
  rw [polynomial_zero,polynomial_one,Semantic09Spine,Semantic09Sum0]
  exact Semantic09BoundaryCell
#print axioms Semantic09Boundary
end AspisRefine.PinnedArithmetic
