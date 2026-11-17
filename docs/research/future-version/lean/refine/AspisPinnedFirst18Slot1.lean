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
theorem First18Slot1Cell28 : (word 1034542385 564792707 969326575 971294031 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1034542385 564792707 969326575 971294031 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First18Slot1Cell27 : (word 1762636648 1350840225 23041542 489250912 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1034542385 564792707 969326575 971294031 0 0 0 0) = (word 2007241263 1260805727 1098485562 87049347 970185934 1671879913 1861472288 575778419) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-129937745924631150) 2007241263 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7327612116364725651) 1260805727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1685275979635946516) 1098485562 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4045699433284098076) 87049347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (634654342908370760) 970185934 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5335138084991429956) 1671879913 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (973019185845246090) 1861472288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4382282341132775758) 575778419 2147483647).mpr (by norm_num)
theorem First18Slot1Cell26 : (word 1068385246 1871874651 1397125877 429548339 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2007241263 1260805727 1098485562 87049347 970185934 1671879913 1861472288 575778419) = (word 1378856227 1370264138 2132807492 1174631796 111614279 1730649107 1046869841 1378969697) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3990732516161736954) 1378856227 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21840234155391868870) 1370264138 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3904628861588996286) 2132807492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13525123200658025897) 1174631796 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5428202379650361002) 111614279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18555747259427919980) 1730649107 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5155119566087562099) 1046869841 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9739922201290414361) 1378969697 2147483647).mpr (by norm_num)
theorem First18Slot1Cell25 : (word 1671177287 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1378856227 1370264138 2132807492 1174631796 111614279 1730649107 1046869841 1378969697) = (word 1504161073 992379855 22968722 1271116218 1338231600 1066675356 969245398 526604807) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5480339273779260348) 1504161073 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24097489153787137630) 992379855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-716567208674591301) 22968722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13785014774828320234) 1271116218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2708387500024394917) 1338231600 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19006183066118725375) 1066675356 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1793349414744424257) 969245398 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13102184260750195631) 526604807 2147483647).mpr (by norm_num)
theorem First18Slot1Cell24 : (word 901976546 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1504161073 992379855 22968722 1271116218 1338231600 1066675356 969245398 526604807) = (word 1543979037 1184340013 842126044 2075436035 1503104575 538350516 206310565 1303541349) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3776012473848205620) 1543979037 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15360508591073172942) 1184340013 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1699375901739255834) 842126044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11165538285576304686) 2075436035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (884672442688705651) 1503104575 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12932916696307510596) 538350516 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (822203497162862898) 206310565 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8575971577616303351) 1303541349 2147483647).mpr (by norm_num)
theorem First18Slot1Cell23 : (word 2094428679 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1543979037 1184340013 842126044 2075436035 1503104575 538350516 206310565 1303541349) = (word 880982318 1551932129 926653396 1478414684 161976628 803139501 1584714850 1757951447) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9662711868338967632) 880982318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18166317227467941972) 1551932129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1153818749434149824) 926653396 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12046138577479129837) 1478414684 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3634726206084359767) 161976628 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14142821196031600070) 803139501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (220861953727496917) 1584714850 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11363457237229108616) 1757951447 2147483647).mpr (by norm_num)
theorem First18Slot1Cell22 : (word 1334445804 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 880982318 1551932129 926653396 1478414684 161976628 803139501 1584714850 1757951447) = (word 1184980208 1661447462 1684814596 475104644 1723547970 194756203 1044117150 233213631) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9260702843417223862) 1184980208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23346175185756299227) 1661447462 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2150393545786412520) 1684814596 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12449350861950783541) 475104644 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4902257233648426182) 1723547970 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18464334642885345624) 194756203 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-251446125436430219) 1044117150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11262012167656908273) 233213631 2147483647).mpr (by norm_num)
theorem First18Slot1Cell21 : (word 1491532939 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1184980208 1661447462 1684814596 475104644 1723547970 194756203 1044117150 233213631) = (word 117382581 1676222530 1636717572 504812313 2047498626 1505243886 582212490 1330573651) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5419229662550502495) 117382581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19278240311755996518) 1676222530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6248950777572547780) 1636717572 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10938217356035235232) 504812313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4640163882722132115) 2047498626 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14405070486661104729) 1505243886 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6720403499519870152) 582212490 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8463379733733114692) 1330573651 2147483647).mpr (by norm_num)
theorem First18Slot1Cell20 : (word 1583684857 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 117382581 1676222530 1636717572 504812313 2047498626 1505243886 582212490 1330573651) = (word 951073186 973949508 811413537 1789812661 2114621269 1536198899 1664328728 514757211) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4942941166084427970) 951073186 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20536846715970009009) 973949508 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (755040362592488886) 811413537 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13534355675853291044) 1789812661 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3244114624700391049) 2114621269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15804745773132091354) 1536198899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3542155268142079282) 1664328728 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11543260683777525115) 514757211 2147483647).mpr (by norm_num)
theorem First18Slot1Cell19 : (word 1013800227 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 951073186 973949508 811413537 1789812661 2114621269 1536198899 1664328728 514757211) = (word 1033259862 913641119 1935510841 261818151 102264868 1337236346 631334317 541019735) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2611790211258765809) 1033259862 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24125909755451680872) 913641119 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3033789120438152950) 1935510841 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15319794164219336676) 261818151 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2085133847413435332) 102264868 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17539991415308646641) 1337236346 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3048052054829805385) 631334317 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12666849917045304462) 541019735 2147483647).mpr (by norm_num)
theorem First18Slot1Cell18 : (word 1487984220 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1033259862 913641119 1935510841 261818151 102264868 1337236346 631334317 541019735) = (word 2146034231 12150535 319477015 469961353 1033212183 9939085 1129501255 1882655315) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1042144623142436913) 2146034231 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15636381146717764454) 12150535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1187166618654310807) 319477015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8944101459151249600) 469961353 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (832400278626697678) 1033212183 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12311614455822704718) 9939085 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3256157842938424746) 1129501255 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8265580178110713744) 1882655315 2147483647).mpr (by norm_num)
theorem First18Slot1Cell17 : (word 105783736 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2146034231 12150535 319477015 469961353 1033212183 9939085 1129501255 1882655315) = (word 1633929544 1108358357 1628059780 526666372 1056960589 1881793999 1707701576 1545609449) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3757156770621162076) 1633929544 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16397176630477537864) 1108358357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3718392761319519100) 1628059780 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8282146181287778910) 526666372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1500796910147478176) 1056960589 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13641200774159226404) 1881793999 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3112453832054285502) 1707701576 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6968702420959659276) 1545609449 2147483647).mpr (by norm_num)
theorem First18Slot1Cell16 : (word 2027429195 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1633929544 1108358357 1628059780 526666372 1056960589 1881793999 1707701576 1545609449) = (word 752553576 1270574898 1922276664 185265097 109064179 833499600 1643542411 2106747166) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2325201039161779594) 752553576 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26206933081048742298) 1270574898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1898440664016904645) 1922276664 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15291312672648174606) 185265097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (932127290112935497) 109064179 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21095077820635064006) 833499600 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4255836344696630868) 1643542411 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12819139992748355917) 2106747166 2147483647).mpr (by norm_num)
theorem First18Slot1Cell15 : (word 208824560 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 752553576 1270574898 1922276664 185265097 109064179 833499600 1643542411 2106747166) = (word 568077333 563158042 243243865 1060342672 1357672168 1037149618 167705026 84336878) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4114553425561135829) 568077333 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24373749208566412428) 563158042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-283225508368610420) 243243865 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11367557843670544459) 1060342672 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2779834875793614568) 1357672168 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19030223237131781956) 1037149618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3507443536396359457) 167705026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10434910466511102299) 84336878 2147483647).mpr (by norm_num)
theorem First18Slot1Cell14 : (word 325675565 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 568077333 563158042 243243865 1060342672 1357672168 1037149618 167705026 84336878) = (word 446937679 1502360348 940304439 1602572648 248967399 798654416 386190599 1816674067) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3129656919816321258) 446937679 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8962600717542561631) 1502360348 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1039218729154760796) 940304439 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7719672532487487198) 1602572648 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-109050789156238558) 248967399 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6889300588901896970) 798654416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (443566602407186964) 386190599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6422240770203810602) 1816674067 2147483647).mpr (by norm_num)
theorem First18Slot1Cell13 : (word 1969117960 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 446937679 1502360348 940304439 1602572648 248967399 798654416 386190599 1816674067) = (word 769824708 337480934 1975389887 496126925 1304874579 427417125 276227336 2000528962) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13468279171286009632) 769824708 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17335293562987143574) 337480934 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4026424328823273999) 1975389887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10385325509747809981) 496126925 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8818801984211768910) 1304874579 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13885410828482778873) 427417125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2271363993975003118) 276227336 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10429895363967109403) 2000528962 2147483647).mpr (by norm_num)
theorem First18Slot1Cell12 : (word 1763200099 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 769824708 337480934 1975389887 496126925 1304874579 427417125 276227336 2000528962) = (word 2095147260 943347133 1492990650 1459167650 1886789358 1269135640 476207819 1698976345) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5293687641780301128) 2095147260 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18219953506423785309) 943347133 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2280396820917127443) 1492990650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9023605316251848493) 1459167650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2608070880397781957) 1886789358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13019474991832926729) 1269135640 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4098444911251105517) 476207819 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9586566198195104771) 1698976345 2147483647).mpr (by norm_num)
theorem First18Slot1Cell11 : (word 433707007 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2095147260 943347133 1492990650 1459167650 1886789358 1269135640 476207819 1698976345) = (word 948473702 593234845 1511285912 1708187565 714394559 1570163786 1067536551 659843352) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7181385569617092695) 948473702 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22869654977952440199) 593234845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2980239212241782028) 1511285912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14798991445969581835) 1708187565 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1295591084830063052) 714394559 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18158244464942429698) 1570163786 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3022692947012078134) 1067536551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13514833006115143438) 659843352 2147483647).mpr (by norm_num)
theorem First18Slot1Cell10 : (word 1465618949 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 948473702 593234845 1511285912 1708187565 714394559 1570163786 1067536551 659843352) = (word 841985345 936713827 1900681004 1329938128 356840180 981439449 1629315160 1391828415) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4085944173548007830) 841985345 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20863635863059304913) 936713827 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (650911787184100744) 1900681004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12239325821815200468) 1329938128 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-364232980876428573) 356840180 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14933183042599317023) 981439449 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1503571723732245328) 1629315160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11776526785810291790) 1391828415 2147483647).mpr (by norm_num)
theorem First18Slot1Cell9 : (word 882056534 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 841985345 936713827 1900681004 1329938128 356840180 981439449 1629315160 1391828415) = (word 1932225446 1846622258 1882815358 1353504532 559003826 394161299 755434217 1263873250) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4054346312824174429) 1932225446 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25287272692253480731) 1846622258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (584492727157156203) 1882815358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12408704284496212343) 1353504532 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1304694259575152197) 559003826 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18283334273807648065) 394161299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2758401657522316166) 755434217 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12013333189723770650) 1263873250 2147483647).mpr (by norm_num)
theorem First18Slot1Cell8 : (word 1540086962 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1932225446 1846622258 1882815358 1353504532 559003826 394161299 755434217 1263873250) = (word 911226873 648411993 275994683 1382054847 54246929 565080141 440266351 1865815349) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3849158954363509932) 911226873 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22367275258526101158) 648411993 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2152416354936127920) 275994683 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12470500961145601698) 1382054847 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1386202500118000198) 54246929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17874351160925718766) 565080141 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2842334034768031473) 440266351 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11483895836169476189) 1865815349 2147483647).mpr (by norm_num)
theorem First18Slot1Cell7 : (word 1180214836 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 911226873 648411993 275994683 1382054847 54246929 565080141 440266351 1865815349) = (word 1392878453 2119345342 2000288693 1926383304 2008170835 841147113 1872517990 1800194234) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12833128444322217952) 1392878453 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13580158244640641226) 2119345342 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3273483926851191734) 2000288693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7889160832814836434) 1926383304 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6956984788850140430) 2008170835 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11366379145512085422) 841147113 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2638725245252820822) 1872517990 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8079986753547077232) 1800194234 2147483647).mpr (by norm_num)
theorem First18Slot1Cell6 : (word 1318007977 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1392878453 2119345342 2000288693 1926383304 2008170835 841147113 1872517990 1800194234) = (word 380880033 885642631 1143768722 1851027635 1079680778 641178983 149903696 1516847389) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5737333019510703974) 380880033 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (33997731060211346677) 885642631 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3216491524332583570) 1143768722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18859310698870143582) 1851027635 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1331637800070514153) 1079680778 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25366646858474504075) 641178983 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4722959618913383375) 149903696 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16555243390936624333) 1516847389 2147483647).mpr (by norm_num)
theorem First18Slot1Cell5 : (word 1477883852 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 380880033 885642631 1143768722 1851027635 1079680778 641178983 149903696 1516847389) = (word 1529365175 142542482 1152583482 1250545894 2010154459 208947677 464550544 1453344067) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11363111351635671586) 1529365175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16932694940096724451) 142542482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1304590449622076561) 1152583482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10116502236260449926) 1250545894 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6428358118358597334) 2010154459 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12068466483378564404) 208947677 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-575189718276803951) 464550544 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10659949241356568203) 1453344067 2147483647).mpr (by norm_num)
theorem First18Slot1Cell4 : (word 40814182 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1529365175 142542482 1152583482 1250545894 2010154459 208947677 464550544 1453344067) = (word 1300826465 353824526 226605595 319955639 1923573897 719126514 2080896657 386124396) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4262470335349672510) 1300826465 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18049242731437316549) 353824526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4789095127405897936) 226605595 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10140118611212124775) 319955639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (695442609406606797) 1923573897 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12887308103785851662) 719126514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3963490196447931366) 2080896657 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9740964204460250047) 386124396 2147483647).mpr (by norm_num)
theorem First18Slot1Cell3 : (word 1287178695 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1300826465 353824526 226605595 319955639 1923573897 719126514 2080896657 386124396) = (word 1093340591 679429078 1537280169 189653690 47221286 342008816 1772393438 1651684233) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4979364217358813935) 1093340591 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18754158473728422985) 679429078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6142594762217309664) 1537280169 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10666036074184385567) 189653690 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7446166930591078246) 47221286 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14221838786222253536) 342008816 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5796612263334980501) 1772393438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7111310429889088823) 1651684233 2147483647).mpr (by norm_num)
theorem First18Slot1Cell2 : (word 1089352998 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1093340591 679429078 1537280169 189653690 47221286 342008816 1772393438 1651684233) = (word 488791749 557400004 1004756353 473277481 141614285 1740316750 1593835789 928586558) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-642557517209533418) 488791749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21438287295317872212) 557400004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1792777610751699463) 1004756353 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9031122446480812063) 473277481 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (664200315448422263) 141614285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16364347363550523864) 1740316750 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4143061532982495238) 1593835789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8184398900093744221) 928586558 2147483647).mpr (by norm_num)
theorem First18Slot1Cell1 : (word 543998030 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 488791749 557400004 1004756353 473277481 141614285 1740316750 1593835789 928586558) = (word 1372248356 1085861075 113625451 1769421757 968948764 1984389223 1624734253 34343851) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2516645649439215382) 1372248356 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18382701250538895879) 1085861075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1055429665540206388) 113625451 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10204883197581929813) 1769421757 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-371839760331501390) 968948764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14271609876037336386) 1984389223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1473864298243492515) 1624734253 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8800362387435271611) 34343851 2147483647).mpr (by norm_num)
theorem First18Slot1Cell0 : (word 1090270613 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1372248356 1085861075 113625451 1769421757 968948764 1984389223 1624734253 34343851) = (word 687704689 65974371 2098347625 818981768 276381704 1549136584 436403857 966331357) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3211962720007755623) 687704689 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19333799478779955197) 65974371 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (371489163071104912) 2098347625 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13841618966535081291) 818981768 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1706209696649438892) 276381704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15628714614455091327) 1549136584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-23550381125905290) 436403857 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10798341762916169373) 966331357 2147483647).mpr (by norm_num)
def First18Slot1Tail29 : List WideExact := []
theorem First18Slot1Horner29 : horner PinnedGamma First18Slot1Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First18Slot1Tail28 : List WideExact := (word 1034542385 564792707 969326575 971294031 0 0 0 0) :: First18Slot1Tail29
theorem First18Slot1Horner28 : horner PinnedGamma First18Slot1Tail28 = (word 1034542385 564792707 969326575 971294031 0 0 0 0) := by
  rw [First18Slot1Tail28]
  exact horner_step _ _ _ _ _ First18Slot1Horner29 First18Slot1Cell28
def First18Slot1Tail27 : List WideExact := (word 1762636648 1350840225 23041542 489250912 0 0 0 0) :: First18Slot1Tail28
theorem First18Slot1Horner27 : horner PinnedGamma First18Slot1Tail27 = (word 2007241263 1260805727 1098485562 87049347 970185934 1671879913 1861472288 575778419) := by
  rw [First18Slot1Tail27]
  exact horner_step _ _ _ _ _ First18Slot1Horner28 First18Slot1Cell27
def First18Slot1Tail26 : List WideExact := (word 1068385246 1871874651 1397125877 429548339 0 0 0 0) :: First18Slot1Tail27
theorem First18Slot1Horner26 : horner PinnedGamma First18Slot1Tail26 = (word 1378856227 1370264138 2132807492 1174631796 111614279 1730649107 1046869841 1378969697) := by
  rw [First18Slot1Tail26]
  exact horner_step _ _ _ _ _ First18Slot1Horner27 First18Slot1Cell26
def First18Slot1Tail25 : List WideExact := (word 1671177287 0 0 0 0 0 0 0) :: First18Slot1Tail26
theorem First18Slot1Horner25 : horner PinnedGamma First18Slot1Tail25 = (word 1504161073 992379855 22968722 1271116218 1338231600 1066675356 969245398 526604807) := by
  rw [First18Slot1Tail25]
  exact horner_step _ _ _ _ _ First18Slot1Horner26 First18Slot1Cell25
def First18Slot1Tail24 : List WideExact := (word 901976546 0 0 0 0 0 0 0) :: First18Slot1Tail25
theorem First18Slot1Horner24 : horner PinnedGamma First18Slot1Tail24 = (word 1543979037 1184340013 842126044 2075436035 1503104575 538350516 206310565 1303541349) := by
  rw [First18Slot1Tail24]
  exact horner_step _ _ _ _ _ First18Slot1Horner25 First18Slot1Cell24
def First18Slot1Tail23 : List WideExact := (word 2094428679 0 0 0 0 0 0 0) :: First18Slot1Tail24
theorem First18Slot1Horner23 : horner PinnedGamma First18Slot1Tail23 = (word 880982318 1551932129 926653396 1478414684 161976628 803139501 1584714850 1757951447) := by
  rw [First18Slot1Tail23]
  exact horner_step _ _ _ _ _ First18Slot1Horner24 First18Slot1Cell23
def First18Slot1Tail22 : List WideExact := (word 1334445804 0 0 0 0 0 0 0) :: First18Slot1Tail23
theorem First18Slot1Horner22 : horner PinnedGamma First18Slot1Tail22 = (word 1184980208 1661447462 1684814596 475104644 1723547970 194756203 1044117150 233213631) := by
  rw [First18Slot1Tail22]
  exact horner_step _ _ _ _ _ First18Slot1Horner23 First18Slot1Cell22
def First18Slot1Tail21 : List WideExact := (word 1491532939 0 0 0 0 0 0 0) :: First18Slot1Tail22
theorem First18Slot1Horner21 : horner PinnedGamma First18Slot1Tail21 = (word 117382581 1676222530 1636717572 504812313 2047498626 1505243886 582212490 1330573651) := by
  rw [First18Slot1Tail21]
  exact horner_step _ _ _ _ _ First18Slot1Horner22 First18Slot1Cell21
def First18Slot1Tail20 : List WideExact := (word 1583684857 0 0 0 0 0 0 0) :: First18Slot1Tail21
theorem First18Slot1Horner20 : horner PinnedGamma First18Slot1Tail20 = (word 951073186 973949508 811413537 1789812661 2114621269 1536198899 1664328728 514757211) := by
  rw [First18Slot1Tail20]
  exact horner_step _ _ _ _ _ First18Slot1Horner21 First18Slot1Cell20
def First18Slot1Tail19 : List WideExact := (word 1013800227 0 0 0 0 0 0 0) :: First18Slot1Tail20
theorem First18Slot1Horner19 : horner PinnedGamma First18Slot1Tail19 = (word 1033259862 913641119 1935510841 261818151 102264868 1337236346 631334317 541019735) := by
  rw [First18Slot1Tail19]
  exact horner_step _ _ _ _ _ First18Slot1Horner20 First18Slot1Cell19
def First18Slot1Tail18 : List WideExact := (word 1487984220 0 0 0 0 0 0 0) :: First18Slot1Tail19
theorem First18Slot1Horner18 : horner PinnedGamma First18Slot1Tail18 = (word 2146034231 12150535 319477015 469961353 1033212183 9939085 1129501255 1882655315) := by
  rw [First18Slot1Tail18]
  exact horner_step _ _ _ _ _ First18Slot1Horner19 First18Slot1Cell18
def First18Slot1Tail17 : List WideExact := (word 105783736 0 0 0 0 0 0 0) :: First18Slot1Tail18
theorem First18Slot1Horner17 : horner PinnedGamma First18Slot1Tail17 = (word 1633929544 1108358357 1628059780 526666372 1056960589 1881793999 1707701576 1545609449) := by
  rw [First18Slot1Tail17]
  exact horner_step _ _ _ _ _ First18Slot1Horner18 First18Slot1Cell17
def First18Slot1Tail16 : List WideExact := (word 2027429195 0 0 0 0 0 0 0) :: First18Slot1Tail17
theorem First18Slot1Horner16 : horner PinnedGamma First18Slot1Tail16 = (word 752553576 1270574898 1922276664 185265097 109064179 833499600 1643542411 2106747166) := by
  rw [First18Slot1Tail16]
  exact horner_step _ _ _ _ _ First18Slot1Horner17 First18Slot1Cell16
def First18Slot1Tail15 : List WideExact := (word 208824560 0 0 0 0 0 0 0) :: First18Slot1Tail16
theorem First18Slot1Horner15 : horner PinnedGamma First18Slot1Tail15 = (word 568077333 563158042 243243865 1060342672 1357672168 1037149618 167705026 84336878) := by
  rw [First18Slot1Tail15]
  exact horner_step _ _ _ _ _ First18Slot1Horner16 First18Slot1Cell15
def First18Slot1Tail14 : List WideExact := (word 325675565 0 0 0 0 0 0 0) :: First18Slot1Tail15
theorem First18Slot1Horner14 : horner PinnedGamma First18Slot1Tail14 = (word 446937679 1502360348 940304439 1602572648 248967399 798654416 386190599 1816674067) := by
  rw [First18Slot1Tail14]
  exact horner_step _ _ _ _ _ First18Slot1Horner15 First18Slot1Cell14
def First18Slot1Tail13 : List WideExact := (word 1969117960 0 0 0 0 0 0 0) :: First18Slot1Tail14
theorem First18Slot1Horner13 : horner PinnedGamma First18Slot1Tail13 = (word 769824708 337480934 1975389887 496126925 1304874579 427417125 276227336 2000528962) := by
  rw [First18Slot1Tail13]
  exact horner_step _ _ _ _ _ First18Slot1Horner14 First18Slot1Cell13
def First18Slot1Tail12 : List WideExact := (word 1763200099 0 0 0 0 0 0 0) :: First18Slot1Tail13
theorem First18Slot1Horner12 : horner PinnedGamma First18Slot1Tail12 = (word 2095147260 943347133 1492990650 1459167650 1886789358 1269135640 476207819 1698976345) := by
  rw [First18Slot1Tail12]
  exact horner_step _ _ _ _ _ First18Slot1Horner13 First18Slot1Cell12
def First18Slot1Tail11 : List WideExact := (word 433707007 0 0 0 0 0 0 0) :: First18Slot1Tail12
theorem First18Slot1Horner11 : horner PinnedGamma First18Slot1Tail11 = (word 948473702 593234845 1511285912 1708187565 714394559 1570163786 1067536551 659843352) := by
  rw [First18Slot1Tail11]
  exact horner_step _ _ _ _ _ First18Slot1Horner12 First18Slot1Cell11
def First18Slot1Tail10 : List WideExact := (word 1465618949 0 0 0 0 0 0 0) :: First18Slot1Tail11
theorem First18Slot1Horner10 : horner PinnedGamma First18Slot1Tail10 = (word 841985345 936713827 1900681004 1329938128 356840180 981439449 1629315160 1391828415) := by
  rw [First18Slot1Tail10]
  exact horner_step _ _ _ _ _ First18Slot1Horner11 First18Slot1Cell10
def First18Slot1Tail9 : List WideExact := (word 882056534 0 0 0 0 0 0 0) :: First18Slot1Tail10
theorem First18Slot1Horner9 : horner PinnedGamma First18Slot1Tail9 = (word 1932225446 1846622258 1882815358 1353504532 559003826 394161299 755434217 1263873250) := by
  rw [First18Slot1Tail9]
  exact horner_step _ _ _ _ _ First18Slot1Horner10 First18Slot1Cell9
def First18Slot1Tail8 : List WideExact := (word 1540086962 0 0 0 0 0 0 0) :: First18Slot1Tail9
theorem First18Slot1Horner8 : horner PinnedGamma First18Slot1Tail8 = (word 911226873 648411993 275994683 1382054847 54246929 565080141 440266351 1865815349) := by
  rw [First18Slot1Tail8]
  exact horner_step _ _ _ _ _ First18Slot1Horner9 First18Slot1Cell8
def First18Slot1Tail7 : List WideExact := (word 1180214836 0 0 0 0 0 0 0) :: First18Slot1Tail8
theorem First18Slot1Horner7 : horner PinnedGamma First18Slot1Tail7 = (word 1392878453 2119345342 2000288693 1926383304 2008170835 841147113 1872517990 1800194234) := by
  rw [First18Slot1Tail7]
  exact horner_step _ _ _ _ _ First18Slot1Horner8 First18Slot1Cell7
def First18Slot1Tail6 : List WideExact := (word 1318007977 0 0 0 0 0 0 0) :: First18Slot1Tail7
theorem First18Slot1Horner6 : horner PinnedGamma First18Slot1Tail6 = (word 380880033 885642631 1143768722 1851027635 1079680778 641178983 149903696 1516847389) := by
  rw [First18Slot1Tail6]
  exact horner_step _ _ _ _ _ First18Slot1Horner7 First18Slot1Cell6
def First18Slot1Tail5 : List WideExact := (word 1477883852 0 0 0 0 0 0 0) :: First18Slot1Tail6
theorem First18Slot1Horner5 : horner PinnedGamma First18Slot1Tail5 = (word 1529365175 142542482 1152583482 1250545894 2010154459 208947677 464550544 1453344067) := by
  rw [First18Slot1Tail5]
  exact horner_step _ _ _ _ _ First18Slot1Horner6 First18Slot1Cell5
def First18Slot1Tail4 : List WideExact := (word 40814182 0 0 0 0 0 0 0) :: First18Slot1Tail5
theorem First18Slot1Horner4 : horner PinnedGamma First18Slot1Tail4 = (word 1300826465 353824526 226605595 319955639 1923573897 719126514 2080896657 386124396) := by
  rw [First18Slot1Tail4]
  exact horner_step _ _ _ _ _ First18Slot1Horner5 First18Slot1Cell4
def First18Slot1Tail3 : List WideExact := (word 1287178695 0 0 0 0 0 0 0) :: First18Slot1Tail4
theorem First18Slot1Horner3 : horner PinnedGamma First18Slot1Tail3 = (word 1093340591 679429078 1537280169 189653690 47221286 342008816 1772393438 1651684233) := by
  rw [First18Slot1Tail3]
  exact horner_step _ _ _ _ _ First18Slot1Horner4 First18Slot1Cell3
def First18Slot1Tail2 : List WideExact := (word 1089352998 0 0 0 0 0 0 0) :: First18Slot1Tail3
theorem First18Slot1Horner2 : horner PinnedGamma First18Slot1Tail2 = (word 488791749 557400004 1004756353 473277481 141614285 1740316750 1593835789 928586558) := by
  rw [First18Slot1Tail2]
  exact horner_step _ _ _ _ _ First18Slot1Horner3 First18Slot1Cell2
def First18Slot1Tail1 : List WideExact := (word 543998030 0 0 0 0 0 0 0) :: First18Slot1Tail2
theorem First18Slot1Horner1 : horner PinnedGamma First18Slot1Tail1 = (word 1372248356 1085861075 113625451 1769421757 968948764 1984389223 1624734253 34343851) := by
  rw [First18Slot1Tail1]
  exact horner_step _ _ _ _ _ First18Slot1Horner2 First18Slot1Cell1
def First18Slot1Tail0 : List WideExact := (word 1090270613 0 0 0 0 0 0 0) :: First18Slot1Tail1
theorem First18Slot1Horner0 : horner PinnedGamma First18Slot1Tail0 = (word 687704689 65974371 2098347625 818981768 276381704 1549136584 436403857 966331357) := by
  rw [First18Slot1Tail0]
  exact horner_step _ _ _ _ _ First18Slot1Horner1 First18Slot1Cell0
theorem First18Slot1Spine : List.ofFn First18Slot1 = First18Slot1Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First18Slot1Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨121402,by omega⟩ : Fin 262144) 1) = (word 687704689 65974371 2098347625 818981768 276381704 1549136584 436403857 966331357) := by
  rw [first_batched_horner,First18Word1,First18Slot1Spine,First18Slot1Horner0]
#print axioms First18Slot1Actual
end AspisRefine.PinnedArithmetic
