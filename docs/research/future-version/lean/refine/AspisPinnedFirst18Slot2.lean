import AspisPinnedFirst18Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First18Slot2Cell28 : (word 1055232645 1436600891 1304137101 150510384 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1055232645 1436600891 1304137101 150510384 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First18Slot2Cell27 : (word 1192333443 967562661 114337539 262059948 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1055232645 1436600891 1304137101 150510384 0 0 0 0) = (word 1074416435 31060628 217867418 1685558612 194739837 570318115 2008374297 1097988517) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2787634927526147278) 1074416435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7768532656525620221) 31060628 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2090264235353844763) 217867418 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4647902962452414231) 1685558612 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (994218812029216001) 194739837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6871357216046608171) 570318115 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2562497241886865605) 2008374297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3868274079829343253) 1097988517 2147483647).mpr (by norm_num)
theorem First18Slot2Cell26 : (word 1677806772 639953662 578235031 1390029197 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1074416435 31060628 217867418 1685558612 194739837 570318115 2008374297 1097988517) = (word 2046540888 1187704920 684490757 714636866 95113918 1803950941 1046976413 1920514365) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5180908309711401557) 2046540888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19776655387242092990) 1187704920 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (334482542336138194) 684490757 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9407483449226055051) 714636866 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (348767349563535009) 95113918 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14315128118714761471) 1803950941 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (217248891410575919) 1046976413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8657110949300289575) 1920514365 2147483647).mpr (by norm_num)
theorem First18Slot2Cell25 : (word 1656157334 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2046540888 1187704920 684490757 714636866 95113918 1803950941 1046976413 1920514365) = (word 909911051 1709903362 180013216 225505122 1669230011 374576592 882349947 2113465799) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9169283940853493151) 909911051 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19732248140363661240) 1709903362 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2092192063238130734) 180013216 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12888179240771054055) 225505122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3731092286968336622) 1669230011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18214748063476745237) 374576592 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-447047259813573194) 882349947 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10920059462138019155) 2113465799 2147483647).mpr (by norm_num)
theorem First18Slot2Cell24 : (word 178657211 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 909911051 1709903362 180013216 225505122 1669230011 374576592 882349947 2113465799) = (word 1259628721 606371415 1532910736 1305735784 1834506558 216793231 2090215529 1203151843) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8178778140779864199) 1259628721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17333316418011914095) 606371415 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (266218146182644884) 1532910736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11049315039606855533) 1305735784 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4244044495628003017) 1834506558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15457604911426116866) 216793231 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1710310245472775219) 2090215529 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8219009026723615118) 1203151843 2147483647).mpr (by norm_num)
theorem First18Slot2Cell23 : (word 454853289 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1259628721 606371415 1532910736 1305735784 1834506558 216793231 2090215529 1203151843) = (word 500186063 974120065 1635739342 2078271683 1364176058 12949781 739935354 405811064) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (907194343937424105) 500186063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27399242757065445438) 974120065 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6079890964980116880) 1635739342 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13198551351862923188) 2078271683 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4177502433101790225) 1364176058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18997728890098195846) 12949781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6416578322901367935) 739935354 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11568003681011667800) 405811064 2147483647).mpr (by norm_num)
theorem First18Slot2Cell22 : (word 1365969220 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 500186063 974120065 1635739342 2078271683 1364176058 12949781 739935354 405811064) = (word 1237409979 321247818 804028535 958882465 868590643 1046681234 2045582318 1564235758) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2342288226753685965) 1237409979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19459022295623610090) 321247818 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3267065367322598190) 804028535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10102808527320816887) 958882465 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-14729353242981187) 868590643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12261663804694116872) 1046681234 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2935987406684269043) 2045582318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10213499855251247082) 1564235758 2147483647).mpr (by norm_num)
theorem First18Slot2Cell21 : (word 65349923 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1237409979 321247818 804028535 958882465 868590643 1046681234 2045582318 1564235758) = (word 1393499351 2024893090 1621118535 110073587 2055821883 1959882127 1169257023 180825604) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3711180045774970362) 1393499351 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23587762790702532620) 2024893090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1685674720627187155) 1621118535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12091762162544047026) 110073587 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1001374085520697698) 2055821883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17855247029685208167) 1959882127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2861833399612663198) 1169257023 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10440238785852658249) 180825604 2147483647).mpr (by norm_num)
theorem First18Slot2Cell20 : (word 835446901 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1393499351 2024893090 1621118535 110073587 2055821883 1959882127 1169257023 180825604) = (word 2016625228 1788497178 423367063 503767601 1763766954 1885378464 10535792 364445636) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4554777018751229738) 2016625228 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21714974716035604526) 1788497178 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4623345195049105835) 423367063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15453974118161435396) 503767601 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4452302633621614426) 1763766954 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18036434015216731459) 1885378464 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6298158317165455409) 10535792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11208259221879621376) 364445636 2147483647).mpr (by norm_num)
theorem First18Slot2Cell19 : (word 71358221 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2016625228 1788497178 423367063 503767601 1763766954 1885378464 10535792 364445636) = (word 606804589 1974161517 1800646969 616410857 1718501736 409384383 767690103 591996941) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2646162839234070376) 606804589 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12625725810649342709) 1974161517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1915184961110637587) 1800646969 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12837433178233650171) 616410857 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (528114982689555930) 1718501736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13031310524971068922) 409384383 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1620831972891119944) 767690103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9123859704681610220) 591996941 2147483647).mpr (by norm_num)
theorem First18Slot2Cell18 : (word 1967351626 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 606804589 1974161517 1800646969 616410857 1718501736 409384383 767690103 591996941) = (word 1921987735 353034444 117314968 117328590 1959408980 1586365430 25114244 1040547103) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1223578584176207901) 1921987735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19640145591191420945) 353034444 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3843856534799767369) 117314968 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11561257710885969287) 117328590 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (764216823357120263) 1959408980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14658491151421746144) 1586365430 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5279727078197198567) 25114244 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9507370954152709656) 1040547103 2147483647).mpr (by norm_num)
theorem First18Slot2Cell17 : (word 1823219905 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1921987735 353034444 117314968 117328590 1959408980 1586365430 25114244 1040547103) = (word 239608190 1782440959 1201962698 332816450 1445653686 1678256095 708129368 1449148864) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3701611778920830439) 239608190 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10395492995699144803) 1782440959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2759885034445493544) 1201962698 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9999723528465289501) 332816450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1112592608733526668) 1445653686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10456200309596250701) 1678256095 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2207240345860820875) 708129368 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7397725567842009428) 1449148864 2147483647).mpr (by norm_num)
theorem First18Slot2Cell16 : (word 1052537811 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 239608190 1782440959 1201962698 332816450 1445653686 1678256095 708129368 1449148864) = (word 27934792 312016329 287939134 1352244306 1963008188 1340506975 771124435 299106070) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6481508553204948054) 27934792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19019540061461088240) 312016329 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1164392332779644017) 287939134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12950042050277541644) 1352244306 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4411280415869818605) 1963008188 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15769265597876479062) 1340506975 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1887828548154071219) 771124435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10650790175203234972) 299106070 2147483647).mpr (by norm_num)
theorem First18Slot2Cell15 : (word 2054301619 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 27934792 312016329 287939134 1352244306 1963008188 1340506975 771124435 299106070) = (word 248478711 1542481474 630079134 832931845 1886050430 196857860 590044651 704129843) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4027471091389144267) 248478711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13957048940589062687) 1542481474 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1221050084098713972) 630079134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10023948825983260497) 832931845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3238267639289375) 1886050430 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9438808711062686459) 196857860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1162877052016435426) 590044651 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8529086775585234106) 704129843 2147483647).mpr (by norm_num)
theorem First18Slot2Cell14 : (word 175749214 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 248478711 1542481474 630079134 832931845 1886050430 196857860 590044651 704129843) = (word 1007732152 795613160 1626001174 1743176455 1290615037 417820994 1541958189 813643798) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2935855296879442074) 1007732152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14614764831640121736) 795613160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2160183156097272017) 1626001174 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9468940053512578407) 1743176455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1228178198877703137) 1290615037 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11023262480078107547) 417820994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2602017443105732613) 1541958189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7454899598446098613) 813643798 2147483647).mpr (by norm_num)
theorem First18Slot2Cell13 : (word 1385615455 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1007732152 795613160 1626001174 1743176455 1290615037 417820994 1541958189 813643798) = (word 1408284999 184860220 1121080685 808000502 581444736 1254949150 813329535 468813362) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1155768840491830130) 1408284999 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24293760793866612930) 184860220 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3899488641572326632) 1121080685 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12238362805874085809) 808000502 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1875427938004528372) 581444736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16574774780213994858) 1254949150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4157230803251070391) 813329535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11458560378903432775) 468813362 2147483647).mpr (by norm_num)
theorem First18Slot2Cell12 : (word 693426984 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1408284999 184860220 1121080685 808000502 581444736 1254949150 813329535 468813362) = (word 464189107 1184608795 338765349 290069209 46046642 803350590 1903136115 1459605221) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-180249264932538828) 464189107 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14876638005228131124) 1184608795 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2286173351057352971) 338765349 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8949561893557871767) 290069209 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2437760622223771892) 46046642 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11384086840360917735) 803350590 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2510952089450850869) 1903136115 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8110428199338622960) 1459605221 2147483647).mpr (by norm_num)
theorem First18Slot2Cell11 : (word 87708430 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 464189107 1184608795 338765349 290069209 46046642 803350590 1903136115 1459605221) = (word 1719966256 1943518319 1849985657 1395372592 1034458394 318027460 2044758972 593632015) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4558103535903317958) 1719966256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18330665014652864256) 1943518319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1719139906162539584) 1849985657 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9357119226750786934) 1395372592 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2211569434927383943) 1034458394 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15199615361572205433) 318027460 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (764377480989069619) 2044758972 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7208240616521628097) 593632015 2147483647).mpr (by norm_num)
theorem First18Slot2Cell10 : (word 1573948331 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1719966256 1943518319 1849985657 1395372592 1034458394 318027460 2044758972 593632015) = (word 37208295 1279002649 1432971160 1757418253 347010253 261697182 1417856498 217640891) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2896496589156837452) 37208295 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27967233891883606523) 1279002649 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5124557674426219388) 1432971160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14476977417759946374) 1757418253 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4022509000305758093) 347010253 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20918019322376468252) 261697182 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5717053957421181280) 1417856498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11984740839782103841) 217640891 2147483647).mpr (by norm_num)
theorem First18Slot2Cell9 : (word 2092005647 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 37208295 1279002649 1432971160 1757418253 347010253 261697182 1417856498 217640891) = (word 1099801373 1359856951 145796641 1249185709 1387962292 1638776818 1737841063 2099105233) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1350213411190375679) 1099801373 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19639749327778280777) 1359856951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (743586734273277373) 145796641 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9401029926393919962) 1249185709 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-483512523771465763) 1387962292 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12884287220131914243) 1638776818 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1748308943904366134) 1737841063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9054511609481634084) 2099105233 2147483647).mpr (by norm_num)
theorem First18Slot2Cell8 : (word 2026172819 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1099801373 1359856951 145796641 1249185709 1387962292 1638776818 1737841063 2099105233) = (word 1890997750 1534677682 482248447 939536101 684430816 599276892 684426402 454088849) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11345565984676286905) 1890997750 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24522108954809549398) 1534677682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1690274244096121360) 482248447 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15567555550889249868) 939536101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4413759871702451119) 684430816 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20451916138243203739) 599276892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-82722162467189921) 684426402 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12625088088090489627) 454088849 2147483647).mpr (by norm_num)
theorem First18Slot2Cell7 : (word 1051421454 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1890997750 1534677682 482248447 939536101 684430816 599276892 684426402 454088849) = (word 2081473830 781567919 2143857085 773860245 179365857 1330334959 1546982104 1827676599) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1717812355162796128) 2081473830 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14053812697536098124) 781567919 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1976982563640138600) 2143857085 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9828353827069592604) 773860245 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (912467017265410059) 179365857 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12696109459834405978) 1330334959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1343169542920947630) 1546982104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7474699452372562589) 1827676599 2147483647).mpr (by norm_num)
theorem First18Slot2Cell6 : (word 5443152 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2081473830 781567919 2143857085 773860245 179365857 1330334959 1546982104 1827676599) = (word 646801602 1604073661 602222140 207249859 1248866697 2067604722 1452345091 1970020017) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2916816789557828712) 646801602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26409290843396172933) 1604073661 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1869840761101429172) 602222140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13471857760487281469) 207249859 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (380642375327781143) 1248866697 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20809331809553347296) 2067604722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4002109987676246874) 1452345091 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12639134092946680755) 1970020017 2147483647).mpr (by norm_num)
theorem First18Slot2Cell5 : (word 1702535515 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 646801602 1604073661 602222140 207249859 1248866697 2067604722 1452345091 1970020017) = (word 81840696 78871768 663346526 1321141415 1471031147 1868445910 54685269 1682000035) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8386665075214671583) 81840696 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21989961434138372606) 78871768 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2162935355965017635) 663346526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14572664931389669773) 1321141415 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4350777568573503048) 1471031147 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19115034022234930301) 1868445910 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1134391471177603140) 54685269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11328173043598345703) 1682000035 2147483647).mpr (by norm_num)
theorem First18Slot2Cell4 : (word 2075847576 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 81840696 78871768 663346526 1321141415 1471031147 1868445910 54685269 1682000035) = (word 1111712878 1511377931 826687717 81368417 1077785588 22437960 1519246469 1498821181) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13085332353638447786) 1111712878 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14447899288490167379) 1511377931 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2744767430441762875) 826687717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10513839041815266192) 81368417 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6715029568209626217) 1077785588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10720832321168492514) 22437960 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1341214088490401091) 1519246469 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10616335126284245282) 1498821181 2147483647).mpr (by norm_num)
theorem First18Slot2Cell3 : (word 169753730 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1111712878 1511377931 826687717 81368417 1077785588 22437960 1519246469 1498821181) = (word 1605666955 204613401 2084321096 2004160166 1559640242 49117647 1380666038 189751) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-927241565532783839) 1605666955 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19544704734801210438) 204613401 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2779081690148611875) 2084321096 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10037585597421041870) 2004160166 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (491441996268982506) 1559640242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16034192966124023474) 49117647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4257420772900896624) 1380666038 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7458578151220609686) 189751 2147483647).mpr (by norm_num)
theorem First18Slot2Cell2 : (word 1243157787 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1605666955 204613401 2084321096 2004160166 1559640242 49117647 1380666038 189751) = (word 1125727314 159499806 703069964 501686575 122975233 2077242058 1228486003 568073137) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5027359197001397046) 1125727314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23363673198837687327) 159499806 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8119810717844587875) 703069964 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11148340781838329709) 501686575 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7187754876189041163) 122975233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14545525920725730627) 2077242058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6646512025994192512) 1228486003 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10925170297726311086) 568073137 2147483647).mpr (by norm_num)
theorem First18Slot2Cell1 : (word 382610683 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1125727314 159499806 703069964 501686575 122975233 2077242058 1228486003 568073137) = (word 2017382633 1380955670 85775692 475078942 39790211 746110864 1504204453 423778053) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1739582045496587719) 2017382633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14906756055551760069) 1380955670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-433640013395785757) 85775692 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9615633453285241280) 475078942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1273824399644169581) 39790211 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12316034577052340010) 746110864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (922182543846921823) 1504204453 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8107706799651135042) 423778053 2147483647).mpr (by norm_num)
theorem First18Slot2Cell0 : (word 249543450 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2017382633 1380955670 85775692 475078942 39790211 746110864 1504204453 423778053) = (word 750563809 921619727 209139237 163821609 1154061488 91700750 2110807995 967314701) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (608727585787440346) 750563809 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14735059478327322623) 921619727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1503217952298513566) 209139237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9311527456203691617) 163821609 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2796499009956168351) 1154061488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13881515902696760246) 91700750 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1383952529979002047) 2110807995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6162652606802675010) 967314701 2147483647).mpr (by norm_num)
def First18Slot2Tail29 : List WideExact := []
theorem First18Slot2Horner29 : horner PinnedGamma First18Slot2Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First18Slot2Tail28 : List WideExact := (word 1055232645 1436600891 1304137101 150510384 0 0 0 0) :: First18Slot2Tail29
theorem First18Slot2Horner28 : horner PinnedGamma First18Slot2Tail28 = (word 1055232645 1436600891 1304137101 150510384 0 0 0 0) := by
  rw [First18Slot2Tail28]
  exact horner_step _ _ _ _ _ First18Slot2Horner29 First18Slot2Cell28
def First18Slot2Tail27 : List WideExact := (word 1192333443 967562661 114337539 262059948 0 0 0 0) :: First18Slot2Tail28
theorem First18Slot2Horner27 : horner PinnedGamma First18Slot2Tail27 = (word 1074416435 31060628 217867418 1685558612 194739837 570318115 2008374297 1097988517) := by
  rw [First18Slot2Tail27]
  exact horner_step _ _ _ _ _ First18Slot2Horner28 First18Slot2Cell27
def First18Slot2Tail26 : List WideExact := (word 1677806772 639953662 578235031 1390029197 0 0 0 0) :: First18Slot2Tail27
theorem First18Slot2Horner26 : horner PinnedGamma First18Slot2Tail26 = (word 2046540888 1187704920 684490757 714636866 95113918 1803950941 1046976413 1920514365) := by
  rw [First18Slot2Tail26]
  exact horner_step _ _ _ _ _ First18Slot2Horner27 First18Slot2Cell26
def First18Slot2Tail25 : List WideExact := (word 1656157334 0 0 0 0 0 0 0) :: First18Slot2Tail26
theorem First18Slot2Horner25 : horner PinnedGamma First18Slot2Tail25 = (word 909911051 1709903362 180013216 225505122 1669230011 374576592 882349947 2113465799) := by
  rw [First18Slot2Tail25]
  exact horner_step _ _ _ _ _ First18Slot2Horner26 First18Slot2Cell25
def First18Slot2Tail24 : List WideExact := (word 178657211 0 0 0 0 0 0 0) :: First18Slot2Tail25
theorem First18Slot2Horner24 : horner PinnedGamma First18Slot2Tail24 = (word 1259628721 606371415 1532910736 1305735784 1834506558 216793231 2090215529 1203151843) := by
  rw [First18Slot2Tail24]
  exact horner_step _ _ _ _ _ First18Slot2Horner25 First18Slot2Cell24
def First18Slot2Tail23 : List WideExact := (word 454853289 0 0 0 0 0 0 0) :: First18Slot2Tail24
theorem First18Slot2Horner23 : horner PinnedGamma First18Slot2Tail23 = (word 500186063 974120065 1635739342 2078271683 1364176058 12949781 739935354 405811064) := by
  rw [First18Slot2Tail23]
  exact horner_step _ _ _ _ _ First18Slot2Horner24 First18Slot2Cell23
def First18Slot2Tail22 : List WideExact := (word 1365969220 0 0 0 0 0 0 0) :: First18Slot2Tail23
theorem First18Slot2Horner22 : horner PinnedGamma First18Slot2Tail22 = (word 1237409979 321247818 804028535 958882465 868590643 1046681234 2045582318 1564235758) := by
  rw [First18Slot2Tail22]
  exact horner_step _ _ _ _ _ First18Slot2Horner23 First18Slot2Cell22
def First18Slot2Tail21 : List WideExact := (word 65349923 0 0 0 0 0 0 0) :: First18Slot2Tail22
theorem First18Slot2Horner21 : horner PinnedGamma First18Slot2Tail21 = (word 1393499351 2024893090 1621118535 110073587 2055821883 1959882127 1169257023 180825604) := by
  rw [First18Slot2Tail21]
  exact horner_step _ _ _ _ _ First18Slot2Horner22 First18Slot2Cell21
def First18Slot2Tail20 : List WideExact := (word 835446901 0 0 0 0 0 0 0) :: First18Slot2Tail21
theorem First18Slot2Horner20 : horner PinnedGamma First18Slot2Tail20 = (word 2016625228 1788497178 423367063 503767601 1763766954 1885378464 10535792 364445636) := by
  rw [First18Slot2Tail20]
  exact horner_step _ _ _ _ _ First18Slot2Horner21 First18Slot2Cell20
def First18Slot2Tail19 : List WideExact := (word 71358221 0 0 0 0 0 0 0) :: First18Slot2Tail20
theorem First18Slot2Horner19 : horner PinnedGamma First18Slot2Tail19 = (word 606804589 1974161517 1800646969 616410857 1718501736 409384383 767690103 591996941) := by
  rw [First18Slot2Tail19]
  exact horner_step _ _ _ _ _ First18Slot2Horner20 First18Slot2Cell19
def First18Slot2Tail18 : List WideExact := (word 1967351626 0 0 0 0 0 0 0) :: First18Slot2Tail19
theorem First18Slot2Horner18 : horner PinnedGamma First18Slot2Tail18 = (word 1921987735 353034444 117314968 117328590 1959408980 1586365430 25114244 1040547103) := by
  rw [First18Slot2Tail18]
  exact horner_step _ _ _ _ _ First18Slot2Horner19 First18Slot2Cell18
def First18Slot2Tail17 : List WideExact := (word 1823219905 0 0 0 0 0 0 0) :: First18Slot2Tail18
theorem First18Slot2Horner17 : horner PinnedGamma First18Slot2Tail17 = (word 239608190 1782440959 1201962698 332816450 1445653686 1678256095 708129368 1449148864) := by
  rw [First18Slot2Tail17]
  exact horner_step _ _ _ _ _ First18Slot2Horner18 First18Slot2Cell17
def First18Slot2Tail16 : List WideExact := (word 1052537811 0 0 0 0 0 0 0) :: First18Slot2Tail17
theorem First18Slot2Horner16 : horner PinnedGamma First18Slot2Tail16 = (word 27934792 312016329 287939134 1352244306 1963008188 1340506975 771124435 299106070) := by
  rw [First18Slot2Tail16]
  exact horner_step _ _ _ _ _ First18Slot2Horner17 First18Slot2Cell16
def First18Slot2Tail15 : List WideExact := (word 2054301619 0 0 0 0 0 0 0) :: First18Slot2Tail16
theorem First18Slot2Horner15 : horner PinnedGamma First18Slot2Tail15 = (word 248478711 1542481474 630079134 832931845 1886050430 196857860 590044651 704129843) := by
  rw [First18Slot2Tail15]
  exact horner_step _ _ _ _ _ First18Slot2Horner16 First18Slot2Cell15
def First18Slot2Tail14 : List WideExact := (word 175749214 0 0 0 0 0 0 0) :: First18Slot2Tail15
theorem First18Slot2Horner14 : horner PinnedGamma First18Slot2Tail14 = (word 1007732152 795613160 1626001174 1743176455 1290615037 417820994 1541958189 813643798) := by
  rw [First18Slot2Tail14]
  exact horner_step _ _ _ _ _ First18Slot2Horner15 First18Slot2Cell14
def First18Slot2Tail13 : List WideExact := (word 1385615455 0 0 0 0 0 0 0) :: First18Slot2Tail14
theorem First18Slot2Horner13 : horner PinnedGamma First18Slot2Tail13 = (word 1408284999 184860220 1121080685 808000502 581444736 1254949150 813329535 468813362) := by
  rw [First18Slot2Tail13]
  exact horner_step _ _ _ _ _ First18Slot2Horner14 First18Slot2Cell13
def First18Slot2Tail12 : List WideExact := (word 693426984 0 0 0 0 0 0 0) :: First18Slot2Tail13
theorem First18Slot2Horner12 : horner PinnedGamma First18Slot2Tail12 = (word 464189107 1184608795 338765349 290069209 46046642 803350590 1903136115 1459605221) := by
  rw [First18Slot2Tail12]
  exact horner_step _ _ _ _ _ First18Slot2Horner13 First18Slot2Cell12
def First18Slot2Tail11 : List WideExact := (word 87708430 0 0 0 0 0 0 0) :: First18Slot2Tail12
theorem First18Slot2Horner11 : horner PinnedGamma First18Slot2Tail11 = (word 1719966256 1943518319 1849985657 1395372592 1034458394 318027460 2044758972 593632015) := by
  rw [First18Slot2Tail11]
  exact horner_step _ _ _ _ _ First18Slot2Horner12 First18Slot2Cell11
def First18Slot2Tail10 : List WideExact := (word 1573948331 0 0 0 0 0 0 0) :: First18Slot2Tail11
theorem First18Slot2Horner10 : horner PinnedGamma First18Slot2Tail10 = (word 37208295 1279002649 1432971160 1757418253 347010253 261697182 1417856498 217640891) := by
  rw [First18Slot2Tail10]
  exact horner_step _ _ _ _ _ First18Slot2Horner11 First18Slot2Cell10
def First18Slot2Tail9 : List WideExact := (word 2092005647 0 0 0 0 0 0 0) :: First18Slot2Tail10
theorem First18Slot2Horner9 : horner PinnedGamma First18Slot2Tail9 = (word 1099801373 1359856951 145796641 1249185709 1387962292 1638776818 1737841063 2099105233) := by
  rw [First18Slot2Tail9]
  exact horner_step _ _ _ _ _ First18Slot2Horner10 First18Slot2Cell9
def First18Slot2Tail8 : List WideExact := (word 2026172819 0 0 0 0 0 0 0) :: First18Slot2Tail9
theorem First18Slot2Horner8 : horner PinnedGamma First18Slot2Tail8 = (word 1890997750 1534677682 482248447 939536101 684430816 599276892 684426402 454088849) := by
  rw [First18Slot2Tail8]
  exact horner_step _ _ _ _ _ First18Slot2Horner9 First18Slot2Cell8
def First18Slot2Tail7 : List WideExact := (word 1051421454 0 0 0 0 0 0 0) :: First18Slot2Tail8
theorem First18Slot2Horner7 : horner PinnedGamma First18Slot2Tail7 = (word 2081473830 781567919 2143857085 773860245 179365857 1330334959 1546982104 1827676599) := by
  rw [First18Slot2Tail7]
  exact horner_step _ _ _ _ _ First18Slot2Horner8 First18Slot2Cell7
def First18Slot2Tail6 : List WideExact := (word 5443152 0 0 0 0 0 0 0) :: First18Slot2Tail7
theorem First18Slot2Horner6 : horner PinnedGamma First18Slot2Tail6 = (word 646801602 1604073661 602222140 207249859 1248866697 2067604722 1452345091 1970020017) := by
  rw [First18Slot2Tail6]
  exact horner_step _ _ _ _ _ First18Slot2Horner7 First18Slot2Cell6
def First18Slot2Tail5 : List WideExact := (word 1702535515 0 0 0 0 0 0 0) :: First18Slot2Tail6
theorem First18Slot2Horner5 : horner PinnedGamma First18Slot2Tail5 = (word 81840696 78871768 663346526 1321141415 1471031147 1868445910 54685269 1682000035) := by
  rw [First18Slot2Tail5]
  exact horner_step _ _ _ _ _ First18Slot2Horner6 First18Slot2Cell5
def First18Slot2Tail4 : List WideExact := (word 2075847576 0 0 0 0 0 0 0) :: First18Slot2Tail5
theorem First18Slot2Horner4 : horner PinnedGamma First18Slot2Tail4 = (word 1111712878 1511377931 826687717 81368417 1077785588 22437960 1519246469 1498821181) := by
  rw [First18Slot2Tail4]
  exact horner_step _ _ _ _ _ First18Slot2Horner5 First18Slot2Cell4
def First18Slot2Tail3 : List WideExact := (word 169753730 0 0 0 0 0 0 0) :: First18Slot2Tail4
theorem First18Slot2Horner3 : horner PinnedGamma First18Slot2Tail3 = (word 1605666955 204613401 2084321096 2004160166 1559640242 49117647 1380666038 189751) := by
  rw [First18Slot2Tail3]
  exact horner_step _ _ _ _ _ First18Slot2Horner4 First18Slot2Cell3
def First18Slot2Tail2 : List WideExact := (word 1243157787 0 0 0 0 0 0 0) :: First18Slot2Tail3
theorem First18Slot2Horner2 : horner PinnedGamma First18Slot2Tail2 = (word 1125727314 159499806 703069964 501686575 122975233 2077242058 1228486003 568073137) := by
  rw [First18Slot2Tail2]
  exact horner_step _ _ _ _ _ First18Slot2Horner3 First18Slot2Cell2
def First18Slot2Tail1 : List WideExact := (word 382610683 0 0 0 0 0 0 0) :: First18Slot2Tail2
theorem First18Slot2Horner1 : horner PinnedGamma First18Slot2Tail1 = (word 2017382633 1380955670 85775692 475078942 39790211 746110864 1504204453 423778053) := by
  rw [First18Slot2Tail1]
  exact horner_step _ _ _ _ _ First18Slot2Horner2 First18Slot2Cell1
def First18Slot2Tail0 : List WideExact := (word 249543450 0 0 0 0 0 0 0) :: First18Slot2Tail1
theorem First18Slot2Horner0 : horner PinnedGamma First18Slot2Tail0 = (word 750563809 921619727 209139237 163821609 1154061488 91700750 2110807995 967314701) := by
  rw [First18Slot2Tail0]
  exact horner_step _ _ _ _ _ First18Slot2Horner1 First18Slot2Cell0
theorem First18Slot2Spine : List.ofFn First18Slot2 = First18Slot2Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First18Slot2Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨121402,by omega⟩ : Fin 262144) 2) = (word 750563809 921619727 209139237 163821609 1154061488 91700750 2110807995 967314701) := by
  rw [first_batched_horner,First18Word2,First18Slot2Spine,First18Slot2Horner0]
#print axioms First18Slot2Actual
end AspisRefine.PinnedArithmetic
