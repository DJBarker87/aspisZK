import AspisPinnedSecondGeometry11
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisCircleGroupOrder
theorem CirclePower364 : (g^(364:Nat)).val = (658152473,1072395370) := by
  exact circle_power_even 182 2049618010 1067206337 658152473 1072395370 CirclePower182 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3062004621183402531) 658152473 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4374730657402658740) 1072395370 2147483647).mpr (by norm_num))
theorem CirclePower365 : (g^(365:Nat)).val = (980841149,1557362981) := by
  exact circle_power_odd 364 658152473 1072395370 980841149 1557362981 CirclePower364 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1359810006774154564) 980841149 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (834545119245479019) 1557362981 2147483647).mpr (by norm_num))
theorem CirclePower730 : (g^(730:Nat)).val = (1891191359,789399230) := by
  exact circle_power_even 365 980841149 1557362981 1891191359 789399230 CirclePower365 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1463330095017566160) 1891191359 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3055051391388210338) 789399230 2147483647).mpr (by norm_num))
theorem CirclePower1460 : (g^(1460:Nat)).val = (1337430864,652877383) := by
  exact circle_power_even 730 1891191359 789399230 1337430864 652877383 CirclePower730 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2953453612031673981) 1337430864 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2985810005154507140) 652877383 2147483647).mpr (by norm_num))
theorem CirclePower1461 : (g^(1461:Nat)).val = (765218013,1050486944) := by
  exact circle_power_odd 1460 1337430864 652877383 765218013 1050486944 CirclePower1460 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-827856237938437481) 765218013 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1695878149302859838) 1050486944 2147483647).mpr (by norm_num))
theorem CirclePower2922 : (g^(2922:Nat)).val = (223950687,1528205078) := by
  exact circle_power_even 1461 765218013 1050486944 223950687 1528205078 CirclePower1461 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-517964212094790967) 223950687 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1607703063940244544) 1528205078 2147483647).mpr (by norm_num))
theorem CirclePower2923 : (g^(2923:Nat)).val = (816398997,1984943076) := by
  exact circle_power_odd 2922 223950687 1528205078 816398997 1984943076 CirclePower2922 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1937782106424735820) 816398997 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (283972121941382557) 1984943076 2147483647).mpr (by norm_num))
theorem CirclePower5846 : (g^(5846:Nat)).val = (1494612212,2133523508) := by
  exact circle_power_even 2923 816398997 1984943076 1494612212 2133523508 CirclePower2923 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3273491692657735767) 1494612212 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3241011072696989544) 2133523508 2147483647).mpr (by norm_num))
theorem CirclePower11692 : (g^(11692:Nat)).val = (1615099153,1814098591) := by
  exact circle_power_even 5846 1494612212 2133523508 1615099153 1814098591 CirclePower5846 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2318056894929093120) 1615099153 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6377580579291759392) 1814098591 2147483647).mpr (by norm_num))
theorem CirclePower11693 : (g^(11693:Nat)).val = (521025387,410226862) := by
  exact circle_power_odd 11692 1615099153 1814098591 521025387 410226862 CirclePower11692 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2300298458245443087) 521025387 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2047964824949483101) 410226862 2147483647).mpr (by norm_num))
theorem CirclePower23386 : (g^(23386:Nat)).val = (444077641,464199164) := by
  exact circle_power_even 11693 521025387 410226862 444077641 464199164 CirclePower11693 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (103181375592132725) 444077641 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (427477219062691188) 464199164 2147483647).mpr (by norm_num))
theorem CirclePower46772 : (g^(46772:Nat)).val = (2142483727,141547617) := by
  exact circle_power_even 23386 444077641 464199164 2142483727 141547617 CirclePower23386 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-18275912622174015) 2142483727 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (412280939406584248) 141547617 2147483647).mpr (by norm_num))
theorem CirclePower93544 : (g^(93544:Nat)).val = (685743345,193996654) := by
  exact circle_power_even 46772 2142483727 141547617 685743345 193996654 CirclePower46772 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4570200792581431840) 685743345 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (606526932036257118) 193996654 2147483647).mpr (by norm_num))
theorem CirclePower187088 : (g^(187088:Nat)).val = (1380173625,243190885) := by
  exact circle_power_even 93544 685743345 193996654 1380173625 243190885 CirclePower93544 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (432609233448593309) 1380173625 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (266063828865535260) 243190885 2147483647).mpr (by norm_num))
theorem CirclePower374176 : (g^(374176:Nat)).val = (930958251,1505483448) := by
  exact circle_power_even 187088 1380173625 243190885 930958251 1505483448 CirclePower187088 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1845737428598557400) 930958251 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (671291290634816250) 1505483448 2147483647).mpr (by norm_num))
theorem CirclePower748352 : (g^(748352:Nat)).val = (450074571,1754996421) := by
  exact circle_power_even 374176 930958251 1505483448 450074571 1754996421 CirclePower374176 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1399797147096989703) 450074571 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2803084475319058896) 1754996421 2147483647).mpr (by norm_num))
theorem CirclePower1496704 : (g^(1496704:Nat)).val = (679795924,1290145393) := by
  exact circle_power_even 748352 450074571 1754996421 679795924 1290145393 CirclePower748352 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2877445318261975200) 679795924 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1579758522576220782) 1290145393 2147483647).mpr (by norm_num))
theorem CirclePower2993408 : (g^(2993408:Nat)).val = (199313146,722571266) := by
  exact circle_power_even 1496704 679795924 1290145393 199313146 722571266 CirclePower1496704 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1202352636792110673) 199313146 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1754071159057556264) 722571266 2147483647).mpr (by norm_num))
theorem CirclePower5986816 : (g^(5986816:Nat)).val = (678945188,277936682) := by
  exact circle_power_even 2993408 199313146 722571266 678945188 277936682 CirclePower2993408 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-482383504280425440) 678945188 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (288035904471325672) 277936682 2147483647).mpr (by norm_num))
theorem CirclePower11973632 : (g^(11973632:Nat)).val = (877272250,1325661731) := by
  exact circle_power_even 5986816 678945188 277936682 877272250 1325661731 CirclePower5986816 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (383717769107186220) 877272250 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (377407545625172432) 1325661731 2147483647).mpr (by norm_num))
theorem CirclePower23947264 : (g^(23947264:Nat)).val = (138097352,372224366) := by
  exact circle_power_even 11973632 877272250 1325661731 138097352 372224366 CirclePower11973632 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-987772424417853861) 138097352 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2325932498986529500) 372224366 2147483647).mpr (by norm_num))
theorem CirclePower133 : (g^(133:Nat)).val = (697736105,1609499589) := by
  exact circle_power_odd 132 198245992 796735524 697736105 1609499589 CirclePower132 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1010270063839608268) 697736105 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (251378263311834464) 1609499589 2147483647).mpr (by norm_num))
theorem CirclePower266 : (g^(266:Nat)).val = (1886029052,1532389385) := by
  exact circle_power_even 133 697736105 1609499589 1886029052 1532389385 CirclePower133 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2103653254770597896) 1886029052 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2246011948455921690) 1532389385 2147483647).mpr (by norm_num))
theorem CirclePower267 : (g^(267:Nat)).val = (437947673,1533647995) := by
  exact circle_power_odd 266 1886029052 1532389385 437947673 1533647995 CirclePower266 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1943087853847640751) 437947673 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2391507139522260566) 1533647995 2147483647).mpr (by norm_num))
theorem CirclePower534 : (g^(534:Nat)).val = (542553737,457499144) := by
  exact circle_power_even 267 437947673 1533647995 542553737 457499144 CirclePower267 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2160278008281405096) 542553737 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1343315141222731270) 457499144 2147483647).mpr (by norm_num))
theorem CirclePower1068 : (g^(1068:Nat)).val = (1555912358,205828074) := by
  exact circle_power_even 534 542553737 457499144 1555912358 205828074 CirclePower534 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (85059090771932433) 1555912358 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (496435740503002256) 205828074 2147483647).mpr (by norm_num))
theorem CirclePower1069 : (g^(1069:Nat)).val = (1800342751,1931379268) := by
  exact circle_power_odd 1068 1555912358 205828074 1800342751 1931379268 CirclePower1068 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-260992428225494186) 1800342751 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1972915265907464782) 1931379268 2147483647).mpr (by norm_num))
theorem CirclePower2138 : (g^(2138:Nat)).val = (1820068143,1784317202) := by
  exact circle_power_even 1069 1800342751 1931379268 1820068143 1784317202 CirclePower1069 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-488991855781967823) 1820068143 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6954289329150972536) 1784317202 2147483647).mpr (by norm_num))
theorem CirclePower2139 : (g^(2139:Nat)).val = (100697681,1253005843) := by
  exact circle_power_odd 2138 1820068143 1784317202 100697681 1253005843 CirclePower2138 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2262535304478142960) 100697681 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2307867927558289093) 1253005843 2147483647).mpr (by norm_num))
theorem CirclePower4278 : (g^(4278:Nat)).val = (629269617,1078194485) := by
  exact circle_power_even 2139 100697681 1253005843 629269617 1078194485 CirclePower2139 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1559883619633362888) 629269617 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (252349565339100166) 1078194485 2147483647).mpr (by norm_num))
theorem CirclePower8556 : (g^(8556:Nat)).val = (1970416515,1354043026) := by
  exact circle_power_even 4278 629269617 1078194485 1970416515 1354043026 CirclePower4278 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-766523096605088536) 1970416515 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1356950061254924490) 1354043026 2147483647).mpr (by norm_num))
theorem CirclePower8557 : (g^(8557:Nat)).val = (64862180,59805959) := by
  exact circle_power_odd 8556 1970416515 1354043026 64862180 59805959 CirclePower8556 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1716942561877863368) 64862180 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2498511439962542897) 59805959 2147483647).mpr (by norm_num))
theorem CirclePower17114 : (g^(17114:Nat)).val = (935022456,422016695) := by
  exact circle_power_even 8557 64862180 59805959 935022456 422016695 CirclePower8557 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (630349662442719) 935022456 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7758289755461240) 422016695 2147483647).mpr (by norm_num))
theorem CirclePower34228 : (g^(34228:Nat)).val = (880715082,394642976) := by
  exact circle_power_even 17114 935022456 422016695 880715082 394642976 CirclePower17114 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (696168902365548911) 880715082 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (789190173263805840) 394642976 2147483647).mpr (by norm_num))
theorem CirclePower34229 : (g^(34229:Nat)).val = (1070458535,1034546236) := by
  exact circle_power_odd 34228 880715082 394642976 1070458535 1034546236 CirclePower34228 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-500411957670475084) 1070458535 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1116757137459700438) 1034546236 2147483647).mpr (by norm_num))
theorem CirclePower68458 : (g^(68458:Nat)).val = (304674407,1707060567) := by
  exact circle_power_even 34229 1070458535 1034546236 304674407 1707060567 CirclePower34229 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (75595560732578529) 304674407 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2214877696356648520) 1707060567 2147483647).mpr (by norm_num))
theorem CirclePower68459 : (g^(68459:Nat)).val = (1636674947,338495523) := by
  exact circle_power_odd 68458 304674407 1707060567 1636674947 338495523 CirclePower68458 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2164572980923734827) 1636674947 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (386330753655635095) 338495523 2147483647).mpr (by norm_num))
theorem CirclePower136918 : (g^(136918:Nat)).val = (1350783401,509905936) := by
  exact circle_power_even 68459 1636674947 338495523 1350783401 509905936 CirclePower68459 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2564125663046409280) 1350783401 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1108014284331524562) 509905936 2147483647).mpr (by norm_num))
theorem CirclePower273836 : (g^(273836:Nat)).val = (2135825594,1073682634) := by
  exact circle_power_even 136918 1350783401 509905936 2135825594 1073682634 CirclePower136918 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1564611732849090705) 2135825594 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1377544948840336672) 1073682634 2147483647).mpr (by norm_num))
theorem CirclePower273837 : (g^(273837:Nat)).val = (1630244173,391712669) := by
  exact circle_power_odd 273836 2135825594 1073682634 1630244173 391712669 CirclePower273836 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1361442269790130594) 1630244173 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2708252107205363130) 391712669 2147483647).mpr (by norm_num))
theorem CirclePower547674 : (g^(547674:Nat)).val = (1396700230,49755519) := by
  exact circle_power_even 273837 1630244173 391712669 1396700230 49755519 CirclePower273837 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2504257248545350368) 1396700230 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1277174592255055474) 49755519 2147483647).mpr (by norm_num))
theorem CirclePower1095348 : (g^(1095348:Nat)).val = (2069702597,260630911) := by
  exact circle_power_even 547674 1396700230 49755519 2069702597 260630911 CirclePower547674 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1948295920811093539) 2069702597 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (138987089662138740) 260630911 2147483647).mpr (by norm_num))
theorem CirclePower2190696 : (g^(2190696:Nat)).val = (1617548199,1846791376) := by
  exact circle_power_even 1095348 2069702597 260630911 1617548199 1846791376 CirclePower1095348 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4215740368259854488) 1617548199 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1078856946710351734) 1846791376 2147483647).mpr (by norm_num))
theorem CirclePower4381392 : (g^(4381392:Nat)).val = (758355924,1776799517) := by
  exact circle_power_even 2190696 1617548199 1846791376 758355924 1776799517 CirclePower2190696 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-794176210379829775) 758355924 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5974548128355063648) 1776799517 2147483647).mpr (by norm_num))
theorem CirclePower8762784 : (g^(8762784:Nat)).val = (1626621496,1620941727) := by
  exact circle_power_even 4381392 758355924 1776799517 1626621496 1620941727 CirclePower4381392 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2581912816145539513) 1626621496 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2694892878954577416) 1620941727 2147483647).mpr (by norm_num))
theorem CirclePower17525568 : (g^(17525568:Nat)).val = (1860554623,1870935521) := by
  exact circle_power_even 8762784 1626621496 1620941727 1860554623 1870935521 CirclePower8762784 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (18445408919535487) 1860554623 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5273317313803127184) 1870935521 2147483647).mpr (by norm_num))
theorem CirclePower35051136 : (g^(35051136:Nat)).val = (1257403514,1981087351) := by
  exact circle_power_even 17525568 1860554623 1870935521 1257403514 1981087351 CirclePower17525568 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-38736218572869312) 1257403514 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6961955465862927166) 1981087351 2147483647).mpr (by norm_num))
theorem CirclePower70102272 : (g^(70102272:Nat)).val = (1058134051,31587824) := by
  exact circle_power_even 35051136 1257403514 1981087351 1058134051 31587824 CirclePower35051136 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2343643495272649005) 1058134051 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4982052393376702828) 31587824 2147483647).mpr (by norm_num))
theorem CirclePower140204544 : (g^(140204544:Nat)).val = (141119504,1007381499) := by
  exact circle_power_even 70102272 1058134051 31587824 141119504 1007381499 CirclePower70102272 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1118649879260615625) 141119504 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (66848304342790048) 1007381499 2147483647).mpr (by norm_num))
theorem CirclePower280409088 : (g^(280409088:Nat)).val = (225379150,1890884281) := by
  exact circle_power_even 140204544 141119504 1007381499 225379150 1890884281 CirclePower140204544 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-994902770118280985) 225379150 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (284322354955312992) 1890884281 2147483647).mpr (by norm_num))
theorem CirclePower560818176 : (g^(560818176:Nat)).val = (372224366,2009386295) := by
  exact circle_power_even 280409088 225379150 1890884281 372224366 2009386295 CirclePower280409088 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3524647602878164461) 372224366 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (852331784000282300) 2009386295 2147483647).mpr (by norm_num))
theorem CirclePower47894528 : (g^(47894528:Nat)).val = (1704229874,2002956191) := by
  exact circle_power_even 23947264 138097352 372224366 1704229874 2002956191 CirclePower23947264 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-119480100014690052) 1704229874 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (102806398588957664) 2002956191 2147483647).mpr (by norm_num))
theorem SecondGeometry12X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨219968,by omega⟩ = (138097352 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(23947264:Int)) = _
  exact circle_nat_coordinate 23947264 _ _ CirclePower23947264
#print axioms SecondGeometry12X0
theorem SecondGeometry12X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨219970,by omega⟩ = (372224366 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(560818176:Int)) = _
  exact circle_nat_coordinate 560818176 _ _ CirclePower560818176
#print axioms SecondGeometry12X1
theorem SecondGeometry12X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨109984,by omega⟩ = (1704229874 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point
  change AspisCircleGroupOrder.X (g^(47894528:Int)) = _
  exact circle_nat_coordinate 47894528 _ _ CirclePower47894528
#print axioms SecondGeometry12X2
end AspisRefine.PinnedArithmetic
