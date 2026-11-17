import AspisPinnedSecondGeometry00
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisCircleGroupOrder
theorem CirclePower7 : (g^(7:Nat)).val = (5042,1805511207) := by
  exact circle_power_odd 6 1351 1206744320 5042 1805511207 CirclePower6 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1530166065098092658) 5042 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1715497461513) 1805511207 2147483647).mpr (by norm_num))
theorem CirclePower14 : (g^(14:Nat)).val = (50843527,408652122) := by
  exact circle_power_even 7 5042 1805511207 50843527 408652122 CirclePower7 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3259870718577175085) 50843527 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (18206775011388) 408652122 2147483647).mpr (by norm_num))
theorem CirclePower15 : (g^(15:Nat)).val = (189750626,1346701334) := by
  exact circle_power_odd 14 50843527 408652122 189750626 1346701334 CirclePower14 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-518175722088351352) 189750626 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (64470194176323965) 1346701334 2147483647).mpr (by norm_num))
theorem CirclePower30 : (g^(30:Nat)).val = (1662541195,209556625) := by
  exact circle_power_even 15 189750626 1346701334 1662541195 209556625 CirclePower15 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1777599182929987680) 1662541195 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (511074842323070168) 209556625 2147483647).mpr (by norm_num))
theorem CirclePower31 : (g^(31:Nat)).val = (1573085977,950501897) := by
  exact circle_power_odd 30 1662541195 209556625 1573085977 950501897 CirclePower30 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-265720274762894985) 1573085977 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2108121891903661735) 950501897 2147483647).mpr (by norm_num))
theorem CirclePower62 : (g^(62:Nat)).val = (440589667,369146577) := by
  exact circle_power_even 31 1573085977 950501897 440589667 369146577 CirclePower31 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1571145634833445920) 440589667 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2990442410565196738) 369146577 2147483647).mpr (by norm_num))
theorem CirclePower63 : (g^(63:Nat)).val = (620740300,969723880) := by
  exact circle_power_odd 62 440589667 369146577 620740300 969723880 CirclePower62 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-468082223174800537) 620740300 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (558672907585926095) 969723880 2147483647).mpr (by norm_num))
theorem CirclePower126 : (g^(126:Nat)).val = (647666107,883025679) := by
  exact circle_power_even 63 620740300 969723880 647666107 883025679 CirclePower63 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-555045883398164400) 647666107 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1203893384376728000) 883025679 2147483647).mpr (by norm_num))
theorem CirclePower252 : (g^(252:Nat)).val = (1105406260,2088944411) := by
  exact circle_power_even 126 647666107 883025679 1105406260 2088944411 CirclePower126 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-360262963616875592) 1105406260 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1143811607797923306) 2088944411 2147483647).mpr (by norm_num))
theorem CirclePower504 : (g^(504:Nat)).val = (1166538521,799975189) := by
  exact circle_power_even 252 1105406260 2088944411 1166538521 799975189 CirclePower252 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3141765752600949321) 1166538521 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4618264457422825720) 799975189 2147483647).mpr (by norm_num))
theorem CirclePower1008 : (g^(1008:Nat)).val = (1430834825,343589054) := by
  exact circle_power_even 504 1166538521 799975189 1430834825 343589054 CirclePower504 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (720851817961281720) 1430834825 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1866403747625510938) 343589054 2147483647).mpr (by norm_num))
theorem CirclePower2016 : (g^(2016:Nat)).val = (218579473,733898632) := by
  exact circle_power_even 1008 1430834825 343589054 218579473 733898632 CirclePower1008 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1929234858404165709) 218579473 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (983238367904011100) 733898632 2147483647).mpr (by norm_num))
theorem CirclePower2017 : (g^(2017:Nat)).val = (169093355,1254280385) := by
  exact circle_power_odd 2016 218579473 733898632 169093355 1254280385 CirclePower2016 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-930592141822367190) 169093355 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (277161357496906543) 1254280385 2147483647).mpr (by norm_num))
theorem CirclePower4034 : (g^(4034:Nat)).val = (270197396,1066284800) := by
  exact circle_power_even 2017 169093355 1254280385 270197396 1066284800 CirclePower2017 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1544626721490592200) 270197396 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (424180956820683350) 1066284800 2147483647).mpr (by norm_num))
theorem CirclePower4035 : (g^(4035:Nat)).val = (1740485168,244608381) := by
  exact circle_power_odd 4034 270197396 1066284800 1740485168 244608381 CirclePower4034 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1352061732544795608) 1740485168 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (342613494804382508) 244608381 2147483647).mpr (by norm_num))
theorem CirclePower8070 : (g^(8070:Nat)).val = (368466381,941554176) := by
  exact circle_power_even 4035 1740485168 244608381 368466381 941554176 CirclePower4035 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2969455359972547063) 368466381 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (851474518197986016) 941554176 2147483647).mpr (by norm_num))
theorem CirclePower16140 : (g^(16140:Nat)).val = (914471810,1991414743) := by
  exact circle_power_even 8070 368466381 941554176 914471810 1991414743 CirclePower8070 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-750756792415801815) 914471810 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (693862119492314112) 1991414743 2147483647).mpr (by norm_num))
theorem CirclePower32280 : (g^(32280:Nat)).val = (1663192940,153061583) := by
  exact circle_power_even 16140 914471810 1991414743 1663192940 153061583 CirclePower16140 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3129473987353079949) 1663192940 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3642185288983789660) 153061583 2147483647).mpr (by norm_num))
theorem CirclePower64560 : (g^(64560:Nat)).val = (204858171,673766491) := by
  exact circle_power_even 32280 1663192940 153061583 204858171 673766491 CirclePower32280 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2742782907475377711) 204858171 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (509141888461648040) 673766491 2147483647).mpr (by norm_num))
theorem CirclePower64561 : (g^(64561:Nat)).val = (1411864139,892619502) := by
  exact circle_power_odd 64560 204858171 673766491 1411864139 892619502 CirclePower64560 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-854343876119506751) 1411864139 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (259762584213688715) 892619502 2147483647).mpr (by norm_num))
theorem CirclePower129122 : (g^(129122:Nat)).val = (780684964,427107687) := by
  exact circle_power_even 64561 1411864139 892619502 780684964 427107687 CirclePower64561 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1196590771643483317) 780684964 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2520514929291677556) 427107687 2147483647).mpr (by norm_num))
theorem CirclePower258244 : (g^(258244:Nat)).val = (1319486841,1423252241) := by
  exact circle_power_even 129122 780684964 427107687 1319486841 1423252241 CirclePower129122 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (427048036721191327) 1319486841 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (666873098499436536) 1423252241 2147483647).mpr (by norm_num))
theorem CirclePower258245 : (g^(258245:Nat)).val = (528082031,612628184) := by
  exact circle_power_odd 258244 1319486841 1423252241 528082031 612628184 CirclePower258244 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1804700666060271661) 528082031 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1673124917527425625) 612628184 2147483647).mpr (by norm_num))
theorem CirclePower516490 : (g^(516490:Nat)).val = (1292029363,1950762676) := by
  exact circle_power_even 258245 528082031 612628184 1292029363 1950762676 CirclePower258245 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-96442660366052895) 1292029363 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (647035871309123408) 1950762676 2147483647).mpr (by norm_num))
theorem CirclePower1032980 : (g^(1032980:Nat)).val = (1892881767,373083314) := by
  exact circle_power_even 516490 1292029363 1950762676 1892881767 373083314 CirclePower516490 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2136135143220495207) 1892881767 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5040885315272910776) 373083314 2147483647).mpr (by norm_num))
theorem CirclePower2065960 : (g^(2065960:Nat)).val = (437101052,857844054) := by
  exact circle_power_even 1032980 1892881767 373083314 437101052 857844054 CirclePower1032980 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3443810224655819693) 437101052 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1412405205285071676) 857844054 2147483647).mpr (by norm_num))
theorem CirclePower4131920 : (g^(4131920:Nat)).val = (516486819,1087381083) := by
  exact circle_power_even 2065960 437101052 857844054 516486819 1087381083 CirclePower2065960 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-544839091323648212) 516486819 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (749929076910689616) 1087381083 2147483647).mpr (by norm_num))
theorem CirclePower8263840 : (g^(8263840:Nat)).val = (258618835,1689951808) := by
  exact circle_power_even 4131920 516486819 1087381083 258618835 1689951808 CirclePower4131920 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-915638985465514128) 258618835 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1123235993198889954) 1689951808 2147483647).mpr (by norm_num))
theorem CirclePower16527680 : (g^(16527680:Nat)).val = (869306702,1986675811) := by
  exact circle_power_even 8263840 258618835 1689951808 869306702 1986675811 CirclePower8263840 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2789053411545711639) 869306702 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (874106735582207360) 1986675811 2147483647).mpr (by norm_num))
theorem CirclePower33055360 : (g^(33055360:Nat)).val = (879097549,2096654090) := by
  exact circle_power_even 16527680 869306702 1986675811 879097549 2096654090 CirclePower16527680 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3191186635870390917) 879097549 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3454061194407170644) 2096654090 2147483647).mpr (by norm_num))
theorem CirclePower66110720 : (g^(66110720:Nat)).val = (306680785,1343302570) := by
  exact circle_power_even 33055360 879097549 2096654090 306680785 1343302570 CirclePower33055360 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3623145872455920699) 306680785 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3686326943239650820) 1343302570 2147483647).mpr (by norm_num))
theorem CirclePower132221440 : (g^(132221440:Nat)).val = (1942484083,727246805) := by
  exact circle_power_even 66110720 306680785 1343302570 1942484083 727246805 CirclePower66110720 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1710408690680388675) 1942484083 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (823930173320234900) 727246805 2147483647).mpr (by norm_num))
theorem CirclePower264442880 : (g^(264442880:Nat)).val = (1574952583,90144755) := by
  exact circle_power_even 132221440 1942484083 727246805 1574952583 90144755 CirclePower132221440 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3244356497325642864) 1574952583 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2825330686250209630) 90144755 2147483647).mpr (by norm_num))
theorem CirclePower528885760 : (g^(528885760:Nat)).val = (384992304,1272838055) := by
  exact circle_power_even 264442880 1574952583 90144755 384992304 1272838055 CirclePower264442880 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2472349561844361864) 384992304 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (283947429462304330) 1272838055 2147483647).mpr (by norm_num))
theorem CirclePower127 : (g^(127:Nat)).val = (215093227,1600453215) := by
  exact circle_power_odd 126 647666107 883025679 215093227 1600453215 CirclePower126 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1119686999689270603) 215093227 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (821248282798434419) 1600453215 2147483647).mpr (by norm_num))
theorem CirclePower254 : (g^(254:Nat)).val = (1336163041,934467179) := by
  exact circle_power_even 127 215093227 1600453215 1336163041 934467179 CirclePower127 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2515185397102562696) 1336163041 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (688493293353749610) 934467179 2147483647).mpr (by norm_num))
theorem CirclePower508 : (g^(508:Nat)).val = (448825931,2045579845) := by
  exact circle_power_even 254 1336163041 934467179 448825931 2045579845 CirclePower254 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (912102763506149640) 448825931 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2497201015214662678) 2045579845 2147483647).mpr (by norm_num))
theorem CirclePower1016 : (g^(1016:Nat)).val = (2040043404,655505031) := by
  exact circle_power_even 508 448825931 2045579845 2040043404 655505031 CirclePower508 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3982952185932207264) 2040043404 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1836218556733921390) 655505031 2147483647).mpr (by norm_num))
theorem CirclePower2032 : (g^(2032:Nat)).val = (921915899,1623882885) := by
  exact circle_power_even 1016 2040043404 655505031 921915899 1623882885 CirclePower1016 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3732090244537596255) 921915899 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2674517429560731048) 1623882885 2147483647).mpr (by norm_num))
theorem CirclePower4064 : (g^(4064:Nat)).val = (1890832283,1131752619) := by
  exact circle_power_even 2032 921915899 1623882885 1890832283 1131752619 CirclePower2032 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1787066699366945024) 1890832283 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2994166899590977230) 1131752619 2147483647).mpr (by norm_num))
theorem CirclePower4065 : (g^(4065:Nat)).val = (1840785235,895790231) := by
  exact circle_power_odd 4064 1890832283 1131752619 1840785235 895790231 CirclePower4064 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1435075697821549871) 1840785235 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2397597692417587147) 895790231 2147483647).mpr (by norm_num))
theorem CirclePower8130 : (g^(8130:Nat)).val = (852369831,1450640410) := by
  exact circle_power_even 4065 1840785235 895790231 852369831 1450640410 CirclePower4065 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2586050143438971864) 852369831 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3297914861764078570) 1450640410 2147483647).mpr (by norm_num))
theorem CirclePower8131 : (g^(8131:Nat)).val = (1062741587,1429930481) := by
  exact circle_power_odd 8130 852369831 1450640410 1062741587 1429930481 CirclePower8130 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1839429189096827768) 1062741587 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1080815026177792733) 1429930481 2147483647).mpr (by norm_num))
theorem CirclePower16262 : (g^(16262:Nat)).val = (810255022,283265116) := by
  exact circle_power_even 8131 1062741587 1429930481 810255022 283265116 CirclePower8131 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-915281499753612792) 810255022 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3039293177355226694) 283265116 2147483647).mpr (by norm_num))
theorem CirclePower32524 : (g^(32524:Nat)).val = (1304689059,935161595) := by
  exact circle_power_even 16262 810255022 283265116 1304689059 935161595 CirclePower16262 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (576274074733727028) 1304689059 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (459033965592825104) 935161595 2147483647).mpr (by norm_num))
theorem CirclePower65048 : (g^(65048:Nat)).val = (2113856602,1362899393) := by
  exact circle_power_even 32524 1304689059 935161595 2113856602 1362899393 CirclePower32524 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (827686331911361456) 2113856602 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2440190202786978210) 1362899393 2147483647).mpr (by norm_num))
theorem CirclePower130096 : (g^(130096:Nat)).val = (480019056,735829408) := by
  exact circle_power_even 65048 2113856602 1362899393 480019056 735829408 CirclePower65048 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2610894978379217955) 480019056 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5761947759509685172) 735829408 2147483647).mpr (by norm_num))
theorem CirclePower130097 : (g^(130097:Nat)).val = (1218104811,543349197) := by
  exact circle_power_odd 130096 480019056 735829408 1218104811 543349197 CirclePower130096 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-933040388095052672) 1218104811 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (608669839744957904) 543349197 2147483647).mpr (by norm_num))
theorem CirclePower260194 : (g^(260194:Nat)).val = (2065314099,1169144692) := by
  exact circle_power_even 130097 1218104811 543349197 2065314099 1169144692 CirclePower130097 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1188550980700800912) 2065314099 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1323712541837373534) 1169144692 2147483647).mpr (by norm_num))
theorem CirclePower520388 : (g^(520388:Nat)).val = (6936615,459364722) := by
  exact circle_power_even 260194 2065314099 1169144692 6936615 459364722 CirclePower260194 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2898623016696406937) 6936615 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4829302032317225016) 459364722 2147483647).mpr (by norm_num))
theorem CirclePower520389 : (g^(520389:Nat)).val = (1038191004,2131789402) := by
  exact circle_power_odd 520388 6936615 459364722 1038191004 2131789402 CirclePower520388 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-582479898551234976) 1038191004 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (8795710750328589) 2131789402 2147483647).mpr (by norm_num))
theorem CirclePower1040778 : (g^(1040778:Nat)).val = (1211479869,352295180) := by
  exact circle_power_even 520389 1038191004 2131789402 1211479869 352295180 CirclePower520389 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3466685493692989588) 1211479869 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4426409159157879216) 352295180 2147483647).mpr (by norm_num))
theorem CirclePower2081556 : (g^(2081556:Nat)).val = (911053424,625427375) := by
  exact circle_power_even 1040778 1211479869 352295180 911053424 625427375 CirclePower1040778 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1343571579141024761) 911053424 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (853597037031462840) 625427375 2147483647).mpr (by norm_num))
theorem CirclePower4163112 : (g^(4163112:Nat)).val = (73082658,309732677) := by
  exact circle_power_even 2081556 911053424 625427375 73082658 309732677 CirclePower2081556 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (438858939982733151) 73082658 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1139595502914164000) 309732677 2147483647).mpr (by norm_num))
theorem CirclePower8326224 : (g^(8326224:Nat)).val = (1352312766,252484079) := by
  exact circle_power_even 4163112 73082658 309732677 1352312766 252484079 CirclePower4163112 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-90593256301241365) 1352312766 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (45272174609230932) 252484079 2147483647).mpr (by norm_num))
theorem CirclePower16652448 : (g^(16652448:Nat)).val = (1653013275,1846177522) := by
  exact circle_power_even 8326224 1352312766 252484079 1653013275 1846177522 CirclePower8326224 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1765001606938092515) 1653013275 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (682874886486905028) 1846177522 2147483647).mpr (by norm_num))
theorem CirclePower33304896 : (g^(33304896:Nat)).val = (483551076,1115816583) := by
  exact circle_power_even 16652448 1653013275 1846177522 483551076 1115816583 CirclePower16652448 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-675918555411834859) 483551076 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6103511903745209100) 1115816583 2147483647).mpr (by norm_num))
theorem CirclePower66609792 : (g^(66609792:Nat)).val = (1620970573,1594499740) := by
  exact circle_power_even 33304896 483551076 1115816583 1620970573 1594499740 CirclePower33304896 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1011225003797038113) 1620970573 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1079108618656586616) 1594499740 2147483647).mpr (by norm_num))
theorem CirclePower133219584 : (g^(133219584:Nat)).val = (1898072453,1734433036) := by
  exact circle_power_even 66609792 1620970573 1594499740 1898072453 1734433036 CirclePower66609792 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (85116177671880729) 1898072453 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5169274314392302040) 1734433036 2147483647).mpr (by norm_num))
theorem CirclePower266439168 : (g^(266439168:Nat)).val = (1423926318,1709089323) := by
  exact circle_power_even 133219584 1898072453 1734433036 1423926318 1709089323 CirclePower133219584 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (594421080469259913) 1423926318 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6584159134409514616) 1709089323 2147483647).mpr (by norm_num))
theorem CirclePower532878336 : (g^(532878336:Nat)).val = (792552255,1354082175) := by
  exact circle_power_even 266439168 1423926318 1709089323 792552255 1354082175 CirclePower266439168 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-893420154899561205) 792552255 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4867234533665005428) 1354082175 2147483647).mpr (by norm_num))
theorem CirclePower1065756672 : (g^(1065756672:Nat)).val = (1272838055,1762491343) := by
  exact circle_power_even 532878336 792552255 1354082175 1272838055 1762491343 CirclePower532878336 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1205399459747145600) 1272838055 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2146361762503109250) 1762491343 2147483647).mpr (by norm_num))
theorem CirclePower1057771520 : (g^(1057771520:Nat)).val = (1715299288,1636884420) := by
  exact circle_power_even 528885760 384992304 1272838055 1715299288 1636884420 CirclePower528885760 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1471897640116954609) 1715299288 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (980065710826657440) 1636884420 2147483647).mpr (by norm_num))
theorem SecondGeometry01X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨143612,by omega⟩ = (384992304 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(528885760:Int)) = _
  exact circle_nat_coordinate 528885760 _ _ CirclePower528885760
#print axioms SecondGeometry01X0
theorem SecondGeometry01X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨143614,by omega⟩ = (1272838055 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(1065756672:Int)) = _
  exact circle_nat_coordinate 1065756672 _ _ CirclePower1065756672
#print axioms SecondGeometry01X1
theorem SecondGeometry01X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨71806,by omega⟩ = (1715299288 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point
  change AspisCircleGroupOrder.X (g^(1057771520:Int)) = _
  exact circle_nat_coordinate 1057771520 _ _ CirclePower1057771520
#print axioms SecondGeometry01X2
end AspisRefine.PinnedArithmetic
