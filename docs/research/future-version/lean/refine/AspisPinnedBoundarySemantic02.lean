import AspisPinnedArithmeticSemantic02
import AspisPinnedBoundaryCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
theorem Semantic02Add27 : (word 239968159 1769524247 799044181 500244097 0 0 0 0) + (word 0 0 0 0 0 0 0 0) = (word 239968159 1769524247 799044181 500244097 0 0 0 0) := by
  ext <;> norm_num [word]
theorem Semantic02Add26 : (word 905756517 1904263826 1770418282 1232318541 0 0 0 0) + (word 239968159 1769524247 799044181 500244097 0 0 0 0) = (word 1145724676 1526304426 421978816 1732562638 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3673788073) 1526304426 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2569462463) 421978816 2147483647).mpr (by norm_num)
theorem Semantic02Add25 : (word 71290859 204698371 1815766556 2120536967 0 0 0 0) + (word 1145724676 1526304426 421978816 1732562638 0 0 0 0) = (word 1217015535 1731002797 90261725 1705615958 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2237745372) 90261725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3853099605) 1705615958 2147483647).mpr (by norm_num)
theorem Semantic02Add24 : (word 12904646 574013317 769273348 1085941069 0 0 0 0) + (word 1217015535 1731002797 90261725 1705615958 0 0 0 0) = (word 1229920181 157532467 859535073 644073380 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2305016114) 157532467 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2791557027) 644073380 2147483647).mpr (by norm_num)
theorem Semantic02Add23 : (word 2025588543 468232331 1555093676 893143465 0 0 0 0) + (word 1229920181 157532467 859535073 644073380 0 0 0 0) = (word 1108025077 625764798 267145102 1537216845 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3255508724) 1108025077 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2414628749) 267145102 2147483647).mpr (by norm_num)
theorem Semantic02Add22 : (word 2129939084 1284688800 160815360 1484075232 0 0 0 0) + (word 1108025077 625764798 267145102 1537216845 0 0 0 0) = (word 1090480514 1910453598 427960462 873808430 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3237964161) 1090480514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3021292077) 873808430 2147483647).mpr (by norm_num)
theorem Semantic02Add21 : (word 528371687 1250238868 4675918 798451675 0 0 0 0) + (word 1090480514 1910453598 427960462 873808430 0 0 0 0) = (word 1618852201 1013208819 432636380 1672260105 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3160692466) 1013208819 2147483647).mpr (by norm_num)
theorem Semantic02Add20 : (word 1110002974 215747466 1832461086 529524883 0 0 0 0) + (word 1618852201 1013208819 432636380 1672260105 0 0 0 0) = (word 581371528 1228956285 117613819 54301341 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2728855175) 581371528 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2265097466) 117613819 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2201784988) 54301341 2147483647).mpr (by norm_num)
theorem Semantic02Add19 : (word 147027434 1783800244 515871938 1110739397 0 0 0 0) + (word 581371528 1228956285 117613819 54301341 0 0 0 0) = (word 728398962 865272882 633485757 1165040738 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3012756529) 865272882 2147483647).mpr (by norm_num)
theorem Semantic02Add18 : (word 2073985365 1704878687 836595277 1162212472 0 0 0 0) + (word 728398962 865272882 633485757 1165040738 0 0 0 0) = (word 654900680 422667922 1470081034 179769563 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2802384327) 654900680 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2570151569) 422667922 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2327253210) 179769563 2147483647).mpr (by norm_num)
theorem Semantic02Add17 : (word 939752468 1333752398 1295763230 1606830033 0 0 0 0) + (word 654900680 422667922 1470081034 179769563 0 0 0 0) = (word 1594653148 1756420320 618360617 1786599596 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2765844264) 618360617 2147483647).mpr (by norm_num)
theorem Semantic02Add16 : (word 1976378207 1904813568 1121569095 1539544880 0 0 0 0) + (word 1594653148 1756420320 618360617 1786599596 0 0 0 0) = (word 1423547708 1513750241 1739929712 1178660829 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3571031355) 1423547708 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3661233888) 1513750241 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3326144476) 1178660829 2147483647).mpr (by norm_num)
theorem Semantic02Add15 : (word 941486193 97235843 1279717390 473587399 0 0 0 0) + (word 1423547708 1513750241 1739929712 1178660829 0 0 0 0) = (word 217550254 1610986084 872163455 1652248228 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2365033901) 217550254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3019647102) 872163455 2147483647).mpr (by norm_num)
theorem Semantic02Add14 : (word 460017210 139522457 477127829 1535716938 0 0 0 0) + (word 217550254 1610986084 872163455 1652248228 0 0 0 0) = (word 677567464 1750508541 1349291284 1040481519 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3187965166) 1040481519 2147483647).mpr (by norm_num)
theorem Semantic02Add13 : (word 1505836505 1930363133 1914484044 1275192140 0 0 0 0) + (word 677567464 1750508541 1349291284 1040481519 0 0 0 0) = (word 35920322 1533388027 1116291681 168190012 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2183403969) 35920322 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3680871674) 1533388027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3263775328) 1116291681 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2315673659) 168190012 2147483647).mpr (by norm_num)
theorem Semantic02Add12 : (word 1215708652 745982501 248424731 1541486044 0 0 0 0) + (word 35920322 1533388027 1116291681 168190012 0 0 0 0) = (word 1251628974 131886881 1364716412 1709676056 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2279370528) 131886881 2147483647).mpr (by norm_num)
theorem Semantic02Add11 : (word 555544862 1008472987 866875179 1188497637 0 0 0 0) + (word 1251628974 131886881 1364716412 1709676056 0 0 0 0) = (word 1807173836 1140359868 84107944 750690046 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2231591591) 84107944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2898173693) 750690046 2147483647).mpr (by norm_num)
theorem Semantic02Add10 : (word 812359723 594790513 1434030514 878300408 0 0 0 0) + (word 1807173836 1140359868 84107944 750690046 0 0 0 0) = (word 472049912 1735150381 1518138458 1628990454 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2619533559) 472049912 2147483647).mpr (by norm_num)
theorem Semantic02Add09 : (word 1509395433 199329791 195746734 952767393 0 0 0 0) + (word 472049912 1735150381 1518138458 1628990454 0 0 0 0) = (word 1981445345 1934480172 1713885192 434274200 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2581757847) 434274200 2147483647).mpr (by norm_num)
theorem Semantic02Add08 : (word 151512037 919911774 875983605 16003755 0 0 0 0) + (word 1981445345 1934480172 1713885192 434274200 0 0 0 0) = (word 2132957382 706908299 442385150 450277955 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2854391946) 706908299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2589868797) 442385150 2147483647).mpr (by norm_num)
theorem Semantic02Add07 : (word 795645962 1497958549 1442498425 785807223 0 0 0 0) + (word 2132957382 706908299 442385150 450277955 0 0 0 0) = (word 781119697 57383201 1884883575 1236085178 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2928603344) 781119697 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2204866848) 57383201 2147483647).mpr (by norm_num)
theorem Semantic02Add06 : (word 1336736790 1544888177 1480388991 80671070 0 0 0 0) + (word 781119697 57383201 1884883575 1236085178 0 0 0 0) = (word 2117856487 1602271378 1217788919 1316756248 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3365272566) 1217788919 2147483647).mpr (by norm_num)
theorem Semantic02Add05 : (word 794789036 1193087619 1826450559 469210407 0 0 0 0) + (word 2117856487 1602271378 1217788919 1316756248 0 0 0 0) = (word 765161876 647875350 896755831 1785966655 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2912645523) 765161876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2795358997) 647875350 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3044239478) 896755831 2147483647).mpr (by norm_num)
theorem Semantic02Add04 : (word 134726877 540183923 382035853 1101670701 0 0 0 0) + (word 765161876 647875350 896755831 1785966655 0 0 0 0) = (word 899888753 1188059273 1278791684 740153709 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2887637356) 740153709 2147483647).mpr (by norm_num)
theorem Semantic02Add03 : (word 1663973047 1931296247 1877818213 949504691 0 0 0 0) + (word 899888753 1188059273 1278791684 740153709 0 0 0 0) = (word 416378153 971871873 1009126250 1689658400 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2563861800) 416378153 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3119355520) 971871873 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3156609897) 1009126250 2147483647).mpr (by norm_num)
theorem Semantic02Add02 : (word 1671093123 946327669 435196592 1573321103 0 0 0 0) + (word 416378153 971871873 1009126250 1689658400 0 0 0 0) = (word 2087471276 1918199542 1444322842 1115495856 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3262979503) 1115495856 2147483647).mpr (by norm_num)
theorem Semantic02Add01 : (word 2144698971 1952824182 933913017 818012128 0 0 0 0) + (word 2087471276 1918199542 1444322842 1115495856 0 0 0 0) = (word 2084686600 1723540077 230752212 1933507984 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (4232170247) 2084686600 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3871023724) 1723540077 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2378235859) 230752212 2147483647).mpr (by norm_num)
theorem Semantic02Add00 : (word 2032010881 32314180 2020836172 2133297085 0 0 0 0) + (word 2084686600 1723540077 230752212 1933507984 0 0 0 0) = (word 1969213834 1755854257 104104737 1919321422 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (4116697481) 1969213834 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2251588384) 104104737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4066805069) 1919321422 2147483647).mpr (by norm_num)
theorem Semantic02BoundaryCell : (word 2032010881 32314180 2020836172 2133297085 0 0 0 0) + (word 1969213834 1755854257 104104737 1919321422 0 0 0 0) = (word 1853741068 1788168437 2124940909 1905134860 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (4001224715) 1853741068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4052618507) 1905134860 2147483647).mpr (by norm_num)
attribute [local irreducible] word
theorem Semantic02Sum28 : Semantic02Tail28.sum = (word 0 0 0 0 0 0 0 0) := by rw [Semantic02Tail28,List.sum_nil,word]; rfl
theorem Semantic02Sum27 : Semantic02Tail27.sum = (word 239968159 1769524247 799044181 500244097 0 0 0 0) := by
  rw [Semantic02Tail27]
  exact sum_step _ _ _ _ Semantic02Sum28 Semantic02Add27
theorem Semantic02Sum26 : Semantic02Tail26.sum = (word 1145724676 1526304426 421978816 1732562638 0 0 0 0) := by
  rw [Semantic02Tail26]
  exact sum_step _ _ _ _ Semantic02Sum27 Semantic02Add26
theorem Semantic02Sum25 : Semantic02Tail25.sum = (word 1217015535 1731002797 90261725 1705615958 0 0 0 0) := by
  rw [Semantic02Tail25]
  exact sum_step _ _ _ _ Semantic02Sum26 Semantic02Add25
theorem Semantic02Sum24 : Semantic02Tail24.sum = (word 1229920181 157532467 859535073 644073380 0 0 0 0) := by
  rw [Semantic02Tail24]
  exact sum_step _ _ _ _ Semantic02Sum25 Semantic02Add24
theorem Semantic02Sum23 : Semantic02Tail23.sum = (word 1108025077 625764798 267145102 1537216845 0 0 0 0) := by
  rw [Semantic02Tail23]
  exact sum_step _ _ _ _ Semantic02Sum24 Semantic02Add23
theorem Semantic02Sum22 : Semantic02Tail22.sum = (word 1090480514 1910453598 427960462 873808430 0 0 0 0) := by
  rw [Semantic02Tail22]
  exact sum_step _ _ _ _ Semantic02Sum23 Semantic02Add22
theorem Semantic02Sum21 : Semantic02Tail21.sum = (word 1618852201 1013208819 432636380 1672260105 0 0 0 0) := by
  rw [Semantic02Tail21]
  exact sum_step _ _ _ _ Semantic02Sum22 Semantic02Add21
theorem Semantic02Sum20 : Semantic02Tail20.sum = (word 581371528 1228956285 117613819 54301341 0 0 0 0) := by
  rw [Semantic02Tail20]
  exact sum_step _ _ _ _ Semantic02Sum21 Semantic02Add20
theorem Semantic02Sum19 : Semantic02Tail19.sum = (word 728398962 865272882 633485757 1165040738 0 0 0 0) := by
  rw [Semantic02Tail19]
  exact sum_step _ _ _ _ Semantic02Sum20 Semantic02Add19
theorem Semantic02Sum18 : Semantic02Tail18.sum = (word 654900680 422667922 1470081034 179769563 0 0 0 0) := by
  rw [Semantic02Tail18]
  exact sum_step _ _ _ _ Semantic02Sum19 Semantic02Add18
theorem Semantic02Sum17 : Semantic02Tail17.sum = (word 1594653148 1756420320 618360617 1786599596 0 0 0 0) := by
  rw [Semantic02Tail17]
  exact sum_step _ _ _ _ Semantic02Sum18 Semantic02Add17
theorem Semantic02Sum16 : Semantic02Tail16.sum = (word 1423547708 1513750241 1739929712 1178660829 0 0 0 0) := by
  rw [Semantic02Tail16]
  exact sum_step _ _ _ _ Semantic02Sum17 Semantic02Add16
theorem Semantic02Sum15 : Semantic02Tail15.sum = (word 217550254 1610986084 872163455 1652248228 0 0 0 0) := by
  rw [Semantic02Tail15]
  exact sum_step _ _ _ _ Semantic02Sum16 Semantic02Add15
theorem Semantic02Sum14 : Semantic02Tail14.sum = (word 677567464 1750508541 1349291284 1040481519 0 0 0 0) := by
  rw [Semantic02Tail14]
  exact sum_step _ _ _ _ Semantic02Sum15 Semantic02Add14
theorem Semantic02Sum13 : Semantic02Tail13.sum = (word 35920322 1533388027 1116291681 168190012 0 0 0 0) := by
  rw [Semantic02Tail13]
  exact sum_step _ _ _ _ Semantic02Sum14 Semantic02Add13
theorem Semantic02Sum12 : Semantic02Tail12.sum = (word 1251628974 131886881 1364716412 1709676056 0 0 0 0) := by
  rw [Semantic02Tail12]
  exact sum_step _ _ _ _ Semantic02Sum13 Semantic02Add12
theorem Semantic02Sum11 : Semantic02Tail11.sum = (word 1807173836 1140359868 84107944 750690046 0 0 0 0) := by
  rw [Semantic02Tail11]
  exact sum_step _ _ _ _ Semantic02Sum12 Semantic02Add11
theorem Semantic02Sum10 : Semantic02Tail10.sum = (word 472049912 1735150381 1518138458 1628990454 0 0 0 0) := by
  rw [Semantic02Tail10]
  exact sum_step _ _ _ _ Semantic02Sum11 Semantic02Add10
theorem Semantic02Sum9 : Semantic02Tail9.sum = (word 1981445345 1934480172 1713885192 434274200 0 0 0 0) := by
  rw [Semantic02Tail9]
  exact sum_step _ _ _ _ Semantic02Sum10 Semantic02Add09
theorem Semantic02Sum8 : Semantic02Tail8.sum = (word 2132957382 706908299 442385150 450277955 0 0 0 0) := by
  rw [Semantic02Tail8]
  exact sum_step _ _ _ _ Semantic02Sum9 Semantic02Add08
theorem Semantic02Sum7 : Semantic02Tail7.sum = (word 781119697 57383201 1884883575 1236085178 0 0 0 0) := by
  rw [Semantic02Tail7]
  exact sum_step _ _ _ _ Semantic02Sum8 Semantic02Add07
theorem Semantic02Sum6 : Semantic02Tail6.sum = (word 2117856487 1602271378 1217788919 1316756248 0 0 0 0) := by
  rw [Semantic02Tail6]
  exact sum_step _ _ _ _ Semantic02Sum7 Semantic02Add06
theorem Semantic02Sum5 : Semantic02Tail5.sum = (word 765161876 647875350 896755831 1785966655 0 0 0 0) := by
  rw [Semantic02Tail5]
  exact sum_step _ _ _ _ Semantic02Sum6 Semantic02Add05
theorem Semantic02Sum4 : Semantic02Tail4.sum = (word 899888753 1188059273 1278791684 740153709 0 0 0 0) := by
  rw [Semantic02Tail4]
  exact sum_step _ _ _ _ Semantic02Sum5 Semantic02Add04
theorem Semantic02Sum3 : Semantic02Tail3.sum = (word 416378153 971871873 1009126250 1689658400 0 0 0 0) := by
  rw [Semantic02Tail3]
  exact sum_step _ _ _ _ Semantic02Sum4 Semantic02Add03
theorem Semantic02Sum2 : Semantic02Tail2.sum = (word 2087471276 1918199542 1444322842 1115495856 0 0 0 0) := by
  rw [Semantic02Tail2]
  exact sum_step _ _ _ _ Semantic02Sum3 Semantic02Add02
theorem Semantic02Sum1 : Semantic02Tail1.sum = (word 2084686600 1723540077 230752212 1933507984 0 0 0 0) := by
  rw [Semantic02Tail1]
  exact sum_step _ _ _ _ Semantic02Sum2 Semantic02Add01
theorem Semantic02Sum0 : Semantic02Tail0.sum = (word 1969213834 1755854257 104104737 1919321422 0 0 0 0) := by
  rw [Semantic02Tail0]
  exact sum_step _ _ _ _ Semantic02Sum1 Semantic02Add00
theorem Semantic02Boundary : (AspisR1.OpeningPolynomialView.polynomial Semantic02Coefficients).eval 0 +
    (AspisR1.OpeningPolynomialView.polynomial Semantic02Coefficients).eval 1 = (word 1853741068 1788168437 2124940909 1905134860 0 0 0 0) := by
  rw [polynomial_zero,polynomial_one,Semantic02Spine,Semantic02Sum0]
  exact Semantic02BoundaryCell
#print axioms Semantic02Boundary
end AspisRefine.PinnedArithmetic
