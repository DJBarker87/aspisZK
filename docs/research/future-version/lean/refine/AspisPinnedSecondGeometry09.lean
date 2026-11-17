import AspisPinnedSecondGeometry08
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisCircleGroupOrder
theorem CirclePower28 : (g^(28:Nat)).val = (1465904841,1488825434) := by
  exact circle_power_even 14 50843527 408652122 1465904841 1488825434 CirclePower14 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-164411492577303155) 1465904841 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (41554630397028588) 1488825434 2147483647).mpr (by norm_num))
theorem CirclePower29 : (g^(29:Nat)).val = (782111509,2035208250) := by
  exact circle_power_odd 28 1465904841 1488825434 782111509 2035208250 CirclePower28 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1887848249763296500) 782111509 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1858784672758586011) 2035208250 2147483647).mpr (by norm_num))
theorem CirclePower58 : (g^(58:Nat)).val = (1487208781,1372260843) := by
  exact circle_power_even 29 782111509 2035208250 1487208781 1372260843 CirclePower29 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3530374208357805419) 1487208781 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3183519591073498500) 1372260843 2147483647).mpr (by norm_num))
theorem CirclePower116 : (g^(116:Nat)).val = (894357328,342875169) := by
  exact circle_power_even 58 1487208781 1372260843 894357328 342875169 CirclePower58 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (328690137052435312) 894357328 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4081676751064124766) 342875169 2147483647).mpr (by norm_num))
theorem CirclePower117 : (g^(117:Nat)).val = (1804617719,1766370095) := by
  exact circle_power_odd 116 894357328 342875169 1804617719 1766370095 CirclePower116 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-434769766316408431) 1804617719 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1134055666576439282) 1766370095 2147483647).mpr (by norm_num))
theorem CirclePower234 : (g^(234:Nat)).val = (1023252104,151076554) := by
  exact circle_power_even 117 1804617719 1766370095 1023252104 151076554 CirclePower117 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (136581799218453936) 1023252104 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6375245543497426610) 151076554 2147483647).mpr (by norm_num))
theorem CirclePower235 : (g^(235:Nat)).val = (1800142309,2130869144) := by
  exact circle_power_odd 234 1023252104 151076554 1800142309 2130869144 CirclePower234 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-191566854603593734) 1800142309 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1297495766083778700) 2130869144 2147483647).mpr (by norm_num))
theorem CirclePower470 : (g^(470:Nat)).val = (266031331,1924825944) := by
  exact circle_power_even 235 1800142309 2130869144 266031331 1924825944 CirclePower235 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1300090976199441255) 266031331 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7671735402114026992) 1924825944 2147483647).mpr (by norm_num))
theorem CirclePower940 : (g^(940:Nat)).val = (869208073,769182738) := by
  exact circle_power_even 470 266031331 1924825944 869208073 769182738 CirclePower470 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3634182245621859575) 869208073 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1024128015651302928) 769182738 2147483647).mpr (by norm_num))
theorem CirclePower941 : (g^(941:Nat)).val = (1462545082,129225031) := by
  exact circle_power_odd 940 869208073 769182738 1462545082 129225031 CirclePower940 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-975332804093095228) 1462545082 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1102166114749412555) 129225031 2147483647).mpr (by norm_num))
theorem CirclePower1882 : (g^(1882:Nat)).val = (307539358,1076115412) := by
  exact circle_power_even 941 1462545082 129225031 307539358 1076115412 CirclePower941 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2122339008245435763) 307539358 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (377994867120695084) 1076115412 2147483647).mpr (by norm_num))
theorem CirclePower1883 : (g^(1883:Nat)).val = (393859850,105473336) := by
  exact circle_power_odd 1882 307539358 1076115412 393859850 105473336 CirclePower1882 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1364527064713437360) 393859850 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (389963544134060458) 105473336 2147483647).mpr (by norm_num))
theorem CirclePower3766 : (g^(3766:Nat)).val = (2071425114,1003786302) := by
  exact circle_power_even 1883 393859850 105473336 2071425114 1003786302 CirclePower1883 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (144000956835053604) 2071425114 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (83083424591919200) 1003786302 2147483647).mpr (by norm_num))
theorem CirclePower3767 : (g^(3767:Nat)).val = (1593338406,1995636014) := by
  exact circle_power_odd 3766 2071425114 1003786302 1593338406 1995636014 CirclePower3766 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1272812894558598318) 1593338406 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2626591537018695426) 1995636014 2147483647).mpr (by norm_num))
theorem CirclePower7534 : (g^(7534:Nat)).val = (137656143,191879267) := by
  exact circle_power_even 3767 1593338406 1995636014 137656143 191879267 CirclePower3767 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1443835824339187360) 137656143 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6359447011005907368) 191879267 2147483647).mpr (by norm_num))
theorem CirclePower7535 : (g^(7535:Nat)).val = (314266086,1052013870) := by
  exact circle_power_odd 7534 137656143 191879267 314266086 1052013870 CirclePower7534 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-243305178869261455) 314266086 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (174549617216337223) 1052013870 2147483647).mpr (by norm_num))
theorem CirclePower15070 : (g^(15070:Nat)).val = (904542107,435680033) := by
  exact circle_power_even 7535 314266086 1052013870 904542107 435680033 CirclePower7535 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1007970009862617504) 904542107 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (661224562685225640) 435680033 2147483647).mpr (by norm_num))
theorem CirclePower30140 : (g^(30140:Nat)).val = (1883976944,887944814) := by
  exact circle_power_even 15070 904542107 435680033 1883976944 887944814 CirclePower15070 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (628379332181118360) 1883976944 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (788181870055299062) 887944814 2147483647).mpr (by norm_num))
theorem CirclePower30141 : (g^(30141:Nat)).val = (72832233,383821281) := by
  exact circle_power_odd 30140 1883976944 887944814 72832233 383821281 CirclePower30140 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1125924518555582034) 72832233 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2388905041027298540) 383821281 2147483647).mpr (by norm_num))
theorem CirclePower60282 : (g^(60282:Nat)).val = (895146473,1514462635) := by
  exact circle_power_even 30141 72832233 383821281 895146473 1514462635 CirclePower30141 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-142014241584714672) 895146473 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (55909121936300946) 1514462635 2147483647).mpr (by norm_num))
theorem CirclePower120564 : (g^(120564:Nat)).val = (52209155,111448842) := by
  exact circle_power_even 60282 895146473 1514462635 52209155 111448842 CirclePower60282 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1492309864686803496) 52209155 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2711331772421072710) 111448842 2147483647).mpr (by norm_num))
theorem CirclePower241128 : (g^(241128:Nat)).val = (482772084,2098141787) := by
  exact circle_power_even 120564 52209155 111448842 482772084 2098141787 CirclePower120564 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-9695048517326939) 482772084 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (11637299733097020) 2098141787 2147483647).mpr (by norm_num))
theorem CirclePower482256 : (g^(482256:Nat)).val = (484426953,1306279819) := by
  exact circle_power_even 241128 482772084 2098141787 484426953 1306279819 CirclePower241128 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-4169130073265850313) 484426953 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2025848566074948216) 1306279819 2147483647).mpr (by norm_num))
theorem CirclePower964512 : (g^(964512:Nat)).val = (1475061298,1148401383) := by
  exact circle_power_even 482256 484426953 1306279819 1475061298 1148401383 CirclePower482256 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1471697492733808552) 1475061298 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1265594304967123014) 1148401383 2147483647).mpr (by norm_num))
theorem CirclePower1929024 : (g^(1929024:Nat)).val = (136958730,1415032236) := by
  exact circle_power_even 964512 1475061298 1148401383 136958730 1415032236 CirclePower964512 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (856980096381132115) 136958730 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3387924869265950268) 1415032236 2147483647).mpr (by norm_num))
theorem CirclePower3858048 : (g^(3858048:Nat)).val = (1332054238,184364399) := by
  exact circle_power_even 1929024 136958730 1415032236 1332054238 184364399 CirclePower1929024 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1983558535195946796) 1332054238 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (387602035903240560) 184364399 2147483647).mpr (by norm_num))
theorem CirclePower7716096 : (g^(7716096:Nat)).val = (2066779136,2023272356) := by
  exact circle_power_even 3858048 1332054238 184364399 2066779136 2023272356 CirclePower3858048 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1740378261355129443) 2066779136 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (491166758048545924) 2023272356 2147483647).mpr (by norm_num))
theorem CirclePower15432192 : (g^(15432192:Nat)).val = (104775412,1572621282) := by
  exact circle_power_even 7716096 2066779136 2023272356 104775412 1572621282 CirclePower7716096 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (177944970451115760) 104775412 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (8363314183652728832) 1572621282 2147483647).mpr (by norm_num))
theorem CirclePower30864384 : (g^(30864384:Nat)).val = (2044342896,305245187) := by
  exact circle_power_even 15432192 104775412 1572621282 2044342896 305245187 CirclePower15432192 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2462159809639553780) 2044342896 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (329544085483036368) 305245187 2147483647).mpr (by norm_num))
theorem CirclePower61728768 : (g^(61728768:Nat)).val = (157276320,1080532830) := by
  exact circle_power_even 30864384 2044342896 305245187 157276320 1080532830 CirclePower30864384 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4086163252239001847) 157276320 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1248051659163283104) 1080532830 2147483647).mpr (by norm_num))
theorem CirclePower16 : (g^(16:Nat)).val = (708158977,683185920) := by
  exact circle_power_even 8 18817 1720333214 708158977 683185920 CirclePower8 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2959546366837490307) 708158977 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (64743020175676) 683185920 2147483647).mpr (by norm_num))
theorem CirclePower17 : (g^(17:Nat)).val = (495401635,1386042346) := by
  exact circle_power_odd 16 708158977 683185920 495401635 1386042346 CirclePower16 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-866287822450814206) 495401635 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (897953956765956911) 1386042346 2147483647).mpr (by norm_num))
theorem CirclePower34 : (g^(34:Nat)).val = (877671024,692632976) := by
  exact circle_power_even 17 495401635 1386042346 877671024 692632976 CirclePower17 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1675690604944510491) 877671024 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1373295288775271420) 692632976 2147483647).mpr (by norm_num))
theorem CirclePower35 : (g^(35:Nat)).val = (1596944750,88648184) := by
  exact circle_power_odd 34 877671024 692632976 1596944750 88648184 CirclePower34 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-878266800812333200) 1596944750 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1112897236521782704) 88648184 2147483647).mpr (by norm_num))
theorem CirclePower70 : (g^(70:Nat)).val = (115184242,829081638) := by
  exact circle_power_even 35 1596944750 88648184 115184242 829081638 CirclePower35 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2542374034026064644) 115184242 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (283132504071668000) 829081638 2147483647).mpr (by norm_num))
theorem CirclePower71 : (g^(71:Nat)).val = (1729511182,267661745) := by
  exact circle_power_odd 70 115184242 829081638 1729511182 267661745 CirclePower70 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1051285318985837590) 1729511182 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (146054982337456442) 267661745 2147483647).mpr (by norm_num))
theorem CirclePower142 : (g^(142:Nat)).val = (2045471800,21567742) := by
  exact circle_power_even 71 1729511182 267661745 2045471800 21567742 CirclePower71 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2919566118926592099) 2045471800 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (925847961942265180) 21567742 2147483647).mpr (by norm_num))
theorem CirclePower284 : (g^(284:Nat)).val = (23079860,1037577460) := by
  exact circle_power_even 142 2045471800 21567742 23079860 1037577460 CirclePower142 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4183489717100261436) 23079860 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (88232416101351200) 1037577460 2147483647).mpr (by norm_num))
theorem CirclePower285 : (g^(285:Nat)).val = (1944626719,1801694631) := by
  exact circle_power_odd 284 23079860 1037577460 1944626719 1801694631 CirclePower284 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1315660486512149860) 1944626719 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (29265537428339700) 1801694631 2147483647).mpr (by norm_num))
theorem CirclePower570 : (g^(570:Nat)).val = (233034296,1384521359) := by
  exact circle_power_even 285 1944626719 1801694631 233034296 1384521359 CirclePower285 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (535469532874478800) 233034296 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7007247037842891378) 1384521359 2147483647).mpr (by norm_num))
theorem CirclePower1140 : (g^(1140:Nat)).val = (1524863199,1850932105) := by
  exact circle_power_even 570 233034296 1384521359 1524863199 1850932105 CirclePower570 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1862594410414991265) 1524863199 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (645281920383056528) 1850932105 2147483647).mpr (by norm_num))
theorem CirclePower1141 : (g^(1141:Nat)).val = (1034228112,536643096) := by
  exact circle_power_odd 1140 1524863199 1850932105 1034228112 536643096 CirclePower1140 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2347003789660551017) 1034228112 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1933544568491465987) 536643096 2147483647).mpr (by norm_num))
theorem CirclePower2282 : (g^(2282:Nat)).val = (1158231352,1873099423) := by
  exact circle_power_even 1141 1034228112 536643096 1158231352 1873099423 CirclePower1141 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (781641975166619328) 1158231352 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1110022751987829504) 1873099423 2147483647).mpr (by norm_num))
theorem CirclePower2283 : (g^(2283:Nat)).val = (1038281292,1566558009) := by
  exact circle_power_odd 2282 1158231352 1873099423 1038281292 1566558009 CirclePower2282 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2375112211702015425) 1038281292 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1468651051851473542) 1566558009 2147483647).mpr (by norm_num))
theorem CirclePower4566 : (g^(4566:Nat)).val = (890617930,1308678087) := by
  exact circle_power_even 2283 1038281292 1566558009 890617930 1308678087 CirclePower2283 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1376075954244854817) 890617930 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3253055747154935256) 1308678087 2147483647).mpr (by norm_num))
theorem CirclePower9132 : (g^(9132:Nat)).val = (758003878,1770026080) := by
  exact circle_power_even 4566 890617930 1308678087 758003878 1770026080 CirclePower4566 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-919438038156494669) 758003878 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2331064337760599820) 1770026080 2147483647).mpr (by norm_num))
theorem CirclePower9133 : (g^(9133:Nat)).val = (809528933,394301755) := by
  exact circle_power_odd 9132 758003878 1770026080 809528933 394301755 CirclePower9132 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2244413994942336084) 809528933 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (961157882723901754) 394301755 2147483647).mpr (by norm_num))
theorem CirclePower18266 : (g^(18266:Nat)).val = (680971814,1467572885) := by
  exact circle_power_even 9133 809528933 394301755 680971814 1467572885 CirclePower9133 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (499863219368038464) 680971814 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (638397358010354830) 1467572885 2147483647).mpr (by norm_num))
theorem CirclePower18267 : (g^(18267:Nat)).val = (237221627,1869108654) := by
  exact circle_power_odd 18266 680971814 1467572885 237221627 1869108654 CirclePower18266 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1860899767932275727) 237221627 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (863480314216902692) 1869108654 2147483647).mpr (by norm_num))
theorem CirclePower36534 : (g^(36534:Nat)).val = (32991277,1587308934) := by
  exact circle_power_even 18267 237221627 1869108654 32991277 1587308934 CirclePower18267 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3437293060141164587) 32991277 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (886785991883320116) 1587308934 2147483647).mpr (by norm_num))
theorem CirclePower36535 : (g^(36535:Nat)).val = (1940633236,983091378) := by
  exact circle_power_odd 36534 32991277 1587308934 1940633236 983091378 CirclePower36534 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2012726494999544128) 1940633236 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (41833332466485839) 983091378 2147483647).mpr (by norm_num))
theorem CirclePower73070 : (g^(73070:Nat)).val = (418148346,1907942866) := by
  exact circle_power_even 36535 1940633236 983091378 418148346 1907942866 CirclePower36535 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2799588699169892812) 418148346 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3815639604343678416) 1907942866 2147483647).mpr (by norm_num))
theorem CirclePower73071 : (g^(73071:Nat)).val = (936737291,677893052) := by
  exact circle_power_odd 73070 418148346 1907942866 936737291 677893052 CirclePower73070 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2419294110860208026) 936737291 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (530217050311780490) 677893052 2147483647).mpr (by norm_num))
theorem CirclePower146142 : (g^(146142:Nat)).val = (1169074885,819159735) := by
  exact circle_power_even 73071 936737291 677893052 1169074885 819159735 CirclePower73071 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (417937762400143977) 1169074885 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1270015402236404264) 819159735 2147483647).mpr (by norm_num))
theorem CirclePower292284 : (g^(292284:Nat)).val = (1531638812,1885217039) := by
  exact circle_power_even 146142 1169074885 819159735 1531638812 1885217039 CirclePower146142 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (695713415292493000) 1531638812 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1915318145983510950) 1885217039 2147483647).mpr (by norm_num))
theorem CirclePower292285 : (g^(292285:Nat)).val = (1284545596,2059131978) := by
  exact circle_power_odd 292284 1531638812 1885217039 1284545596 2059131978 CirclePower292284 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2390477491309774473) 1284545596 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1942136125952108354) 2059131978 2147483647).mpr (by norm_num))
theorem CirclePower584570 : (g^(584570:Nat)).val = (1632310766,1386076821) := by
  exact circle_power_even 292285 1284545596 2059131978 1632310766 1386076821 CirclePower292285 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2589967114619197268) 1632310766 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5290097827845337776) 1386076821 2147483647).mpr (by norm_num))
theorem CirclePower1169140 : (g^(1169140:Nat)).val = (43107609,2118454177) := by
  exact circle_power_even 584570 1632310766 1386076821 43107609 2118454177 CirclePower584570 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (743229483086040715) 43107609 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4525016234842709772) 2118454177 2147483647).mpr (by norm_num))
theorem CirclePower2338280 : (g^(2338280:Nat)).val = (71131446,584438043) := by
  exact circle_power_even 1169140 43107609 2118454177 71131446 584438043 CirclePower1169140 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-4485989834095050448) 71131446 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (182642988693065586) 584438043 2147483647).mpr (by norm_num))
theorem CirclePower4676560 : (g^(4676560:Nat)).val = (1368643019,1003975466) := by
  exact circle_power_even 2338280 71131446 584438043 1368643019 1003975466 CirclePower2338280 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-336508143495618933) 1368643019 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (83143846192000356) 1003975466 2147483647).mpr (by norm_num))
theorem CirclePower9353120 : (g^(9353120:Nat)).val = (1196845208,265777441) := by
  exact circle_power_even 4676560 1368643019 1003975466 1196845208 265777441 CirclePower4676560 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (865216977127517205) 1196845208 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2748168025576343708) 265777441 2147483647).mpr (by norm_num))
theorem CirclePower18706240 : (g^(18706240:Nat)).val = (1362878778,1033210900) := by
  exact circle_power_even 9353120 1196845208 265777441 1362878778 1033210900 CirclePower9353120 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1361800803768054783) 1362878778 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (636188913310705456) 1033210900 2147483647).mpr (by norm_num))
theorem CirclePower37412480 : (g^(37412480:Nat)).val = (2095172712,1331791088) := by
  exact circle_power_even 18706240 1362878778 1033210900 2095172712 1331791088 CirclePower18706240 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (789913799643963284) 2095172712 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2816282417616560400) 1331791088 2147483647).mpr (by norm_num))
theorem CirclePower74824960 : (g^(74824960:Nat)).val = (1471801655,870286577) := by
  exact circle_power_even 37412480 2095172712 1331791088 1471801655 870286577 CirclePower37412480 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2616081191033211200) 1471801655 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5580664691324781312) 870286577 2147483647).mpr (by norm_num))
theorem CirclePower149649920 : (g^(149649920:Nat)).val = (136700347,1668700520) := by
  exact circle_power_even 74824960 1471801655 870286577 136700347 1668700520 CirclePower74824960 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1408801385554362096) 136700347 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2561778448705769870) 1668700520 2147483647).mpr (by norm_num))
theorem CirclePower299299840 : (g^(299299840:Nat)).val = (1866075147,1019811927) := by
  exact circle_power_even 149649920 136700347 1668700520 1866075147 1019811927 CirclePower149649920 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2765874440578349991) 1866075147 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (456223880246160880) 1019811927 2147483647).mpr (by norm_num))
theorem CirclePower598599680 : (g^(598599680:Nat)).val = (1080532830,1990207327) := by
  exact circle_power_even 299299840 1866075147 1019811927 1080532830 1990207327 CirclePower299299840 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2442220087799618280) 1080532830 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3806091383177756538) 1990207327 2147483647).mpr (by norm_num))
theorem CirclePower123457536 : (g^(123457536:Nat)).val = (2105298037,1269357496) := by
  exact circle_power_even 61728768 157276320 1080532830 2105298037 1269357496 CirclePower61728768 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1142815355875066500) 2105298037 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (339884454283171200) 1269357496 2147483647).mpr (by norm_num))
theorem SecondGeometry09X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨252640,by omega⟩ = (157276320 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(61728768:Int)) = _
  exact circle_nat_coordinate 61728768 _ _ CirclePower61728768
#print axioms SecondGeometry09X0
theorem SecondGeometry09X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨252642,by omega⟩ = (1080532830 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(598599680:Int)) = _
  exact circle_nat_coordinate 598599680 _ _ CirclePower598599680
#print axioms SecondGeometry09X1
theorem SecondGeometry09X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨126320,by omega⟩ = (2105298037 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point
  change AspisCircleGroupOrder.X (g^(123457536:Int)) = _
  exact circle_nat_coordinate 123457536 _ _ CirclePower123457536
#print axioms SecondGeometry09X2
end AspisRefine.PinnedArithmetic
