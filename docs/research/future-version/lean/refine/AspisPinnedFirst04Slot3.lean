import AspisPinnedFirst04Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First04Slot3Cell28 : (word 1397473273 823530099 924328148 1784608657 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1397473273 823530099 924328148 1784608657 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First04Slot3Cell27 : (word 1279725290 2081504145 252750276 1135796928 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1397473273 823530099 924328148 1784608657 0 0 0 0) = (word 501601748 1044850240 507857565 1029455630 1947367736 1390258254 1046147727 2018580265) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2777020139768791030) 501601748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9765109774658952970) 1044850240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1283283846533939941) 507857565 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5886463268292815038) 1029455630 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-397394353043398313) 1947367736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7180431144323751971) 1390258254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-239668421023636255) 1046147727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6331908754137820219) 2018580265 2147483647).mpr (by norm_num)
theorem First04Slot3Cell26 : (word 773138958 1162378373 292429134 1394949302 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 501601748 1044850240 507857565 1029455630 1947367736 1390258254 1046147727 2018580265) = (word 753901838 133671903 1294970932 1390310519 1770812778 1153701033 185425701 227940708) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10652490319773687788) 753901838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21188913112175829870) 133671903 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-727637605861958323) 1294970932 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13665465788395649790) 1390310519 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4795317474308047592) 1770812778 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16789921981918118522) 1153701033 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (965224641016826304) 185425701 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11638151238458019738) 227940708 2147483647).mpr (by norm_num)
theorem First04Slot3Cell25 : (word 1108797346 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 753901838 133671903 1294970932 1390310519 1770812778 1153701033 185425701 227940708) = (word 1653203780 241286016 798922463 777651839 823971152 530683893 1314278650 1241636771) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1629735051123631601) 1653203780 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14204096209658023679) 241286016 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3354537723494083148) 798922463 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9601986407612010230) 777651839 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1481341221321260372) 823971152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9265192127484686758) 530683893 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2886145448672428285) 1314278650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9291831042213900653) 1241636771 2147483647).mpr (by norm_num)
theorem First04Slot3Cell24 : (word 1588011443 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1653203780 241286016 798922463 777651839 823971152 530683893 1314278650 1241636771) = (word 319482165 270453558 357313164 1762617811 1351028191 1166717131 2093333691 1332497549) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1844408362603890566) 319482165 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18192964612027711833) 270453558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3090011503458799709) 357313164 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9439186684782703939) 1762617811 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2038769599414057363) 1351028191 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14098740488915459387) 1166717131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3138987725917905746) 2093333691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8228908471199097660) 1332497549 2147483647).mpr (by norm_num)
theorem First04Slot3Cell23 : (word 58817272 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 319482165 270453558 357313164 1762617811 1351028191 1166717131 2093333691 1332497549) = (word 1278897638 1222815112 488813338 398710771 899018921 942533926 2005203280 258757602) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7167843277563165472) 1278897638 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23648795430494396728) 1222815112 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (147424493009842051) 488813338 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12739023666150351585) 398710771 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1084122099273099450) 899018921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16599830931900008594) 942533926 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (990699285710741968) 2005203280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11298792678450369464) 258757602 2147483647).mpr (by norm_num)
theorem First04Slot3Cell22 : (word 46476393 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1278897638 1222815112 488813338 398710771 899018921 942533926 2005203280 258757602) = (word 1830790248 1163557977 533200482 1012072012 1702231194 281011234 812190567 1037931854) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3616377025465400555) 1830790248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18870620594755774831) 1163557977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3289638031521854889) 533200482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11012146325778922704) 1012072012 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4837032102810930806) 1702231194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15341286210642476817) 281011234 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3924465851763001754) 812190567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7496219065234341441) 1037931854 2147483647).mpr (by norm_num)
theorem First04Slot3Cell21 : (word 1542118207 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1830790248 1163557977 533200482 1012072012 1702231194 281011234 812190567 1037931854) = (word 833737299 1486712248 1488792460 1742277436 934078213 1522645711 1873201154 468615278) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2759631313659351438) 833737299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17319971603322478820) 1486712248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3985142302805919725) 1488792460 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11042902518581985424) 1742277436 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1258807287913155047) 934078213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14256696821417889370) 1522645711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3092409958593061648) 1873201154 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8728911168085154689) 468615278 2147483647).mpr (by norm_num)
theorem First04Slot3Cell20 : (word 917362966 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 833737299 1486712248 1488792460 1742277436 934078213 1522645711 1873201154 468615278) = (word 1498912149 1387319590 46153692 76226417 1253406700 2007077861 910661313 2017624118) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1848760887722651123) 1498912149 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25992611923977319288) 1387319590 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1236886901385569201) 46153692 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14993909985843411980) 76226417 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (841608781067025016) 1253406700 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19047411849683637136) 2007077861 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2598884815736760016) 910661313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12962991755291453328) 2017624118 2147483647).mpr (by norm_num)
theorem First04Slot3Cell19 : (word 1538081298 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1498912149 1387319590 46153692 76226417 1253406700 2007077861 910661313 2017624118) = (word 485364477 222651582 1824080122 22503377 1039521450 880190987 567788657 505262678) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9403316071325456566) 485364477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17450803225025968788) 222651582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1744635429046082985) 1824080122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13384454729193036411) 22503377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4002372882279929720) 1039521450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17115532394324654584) 880190987 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (192550217650773411) 567788657 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9922785640606601317) 505262678 2147483647).mpr (by norm_num)
theorem First04Slot3Cell18 : (word 1038563845 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 485364477 222651582 1824080122 22503377 1039521450 880190987 567788657 505262678) = (word 1957299979 796249634 1535498193 780295023 153530773 1186986580 32524531 2100796857) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3161216975404546781) 1957299979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13906413708545542898) 796249634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3600291408433920997) 1535498193 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7269788043492157443) 780295023 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2726143553439549272) 153530773 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9485237040065499304) 1186986580 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5209515252837282791) 32524531 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6852317155116382573) 2100796857 2147483647).mpr (by norm_num)
theorem First04Slot3Cell17 : (word 174682902 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1957299979 796249634 1535498193 780295023 153530773 1186986580 32524531 2100796857) = (word 1842017874 440327122 750876673 1908750578 1098674785 1786911135 1922788217 465068236) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9613528420925362007) 1842017874 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16904808407096817778) 440327122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-998638568652326661) 750876673 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10339924773400191832) 1908750578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4964908983047798985) 1098674785 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14835063186280981216) 1786911135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (409408228690912831) 1922788217 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10475692764043811496) 465068236 2147483647).mpr (by norm_num)
theorem First04Slot3Cell16 : (word 1738220096 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1842017874 440327122 750876673 1908750578 1098674785 1786911135 1922788217 465068236) = (word 1134335554 1617775131 17742267 1710457066 19214841 1781652196 2068901279 1537887547) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2000676129691386127) 1134335554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24031665623831021816) 1617775131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2664841940383031930) 17742267 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14671232096861561135) 1710457066 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3653969278945341074) 19214841 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18109867192652366427) 1781652196 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2134344588202311535) 2068901279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12464025872903967292) 1537887547 2147483647).mpr (by norm_num)
theorem First04Slot3Cell15 : (word 552531401 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1134335554 1617775131 17742267 1710457066 19214841 1781652196 2068901279 1537887547) = (word 320912587 1448623236 873034994 1166814268 895696917 90198627 677539532 131969529) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11295338607190806006) 320912587 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23753300297892422389) 1448623236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4221122099375090350) 873034994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14679398660947363228) 1166814268 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4911922145690874260) 895696917 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20133447789660049967) 90198627 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2591540091510821180) 677539532 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12067769004235360773) 131969529 2147483647).mpr (by norm_num)
theorem First04Slot3Cell14 : (word 151993893 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 320912587 1448623236 873034994 1166814268 895696917 90198627 677539532 131969529) = (word 2143645109 244548420 155678397 1572752255 80104875 2012546604 2071030292 862998663) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-984121496201459639) 2143645109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13455363533484943249) 244548420 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1571587767071713598) 155678397 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7851686718835045517) 1572752255 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-318236507806924159) 80104875 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9629273751257410368) 2012546604 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1760089934298298660) 2071030292 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6687582180078661479) 862998663 2147483647).mpr (by norm_num)
theorem First04Slot3Cell13 : (word 101140237 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2143645109 244548420 155678397 1572752255 80104875 2012546604 2071030292 862998663) = (word 375426386 2094950674 1542543574 1356151686 1483738512 343887540 2130933230 594115634) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4737813286032982659) 375426386 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21505219498081952427) 2094950674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-134890455712150234) 1542543574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13167636855163423643) 1356151686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1894616102577241843) 1483738512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17760816908628204783) 343887540 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-266440205212802600) 2130933230 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10955856398106456446) 594115634 2147483647).mpr (by norm_num)
theorem First04Slot3Cell12 : (word 880707213 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 375426386 2094950674 1542543574 1356151686 1483738512 343887540 2130933230 594115634) = (word 138654127 600874136 730732564 1624840770 146855739 1860152275 2141295507 1490653199) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (945796702160512897) 138654127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27068781292270213692) 600874136 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3357386276731776516) 730732564 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14073802298651883776) 1624840770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1583784645249163198) 146855739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19310869601526722722) 1860152275 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4929244821271424890) 2141295507 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11457162801862772306) 1490653199 2147483647).mpr (by norm_num)
theorem First04Slot3Cell11 : (word 1415000444 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 138654127 600874136 730732564 1624840770 146855739 1860152275 2141295507 1490653199) = (word 1429987779 1687782450 324856306 433623926 491909335 701081789 2027834347 396808655) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9384553426300099325) 1429987779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24304554915762750548) 1687782450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3576904719099733573) 324856306 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13026829102433657690) 433623926 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4062195274652478719) 491909335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17929157299522721173) 701081789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-987457294335305145) 2027834347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12055606546181821757) 396808655 2147483647).mpr (by norm_num)
theorem First04Slot3Cell10 : (word 810563521 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1429987779 1687782450 324856306 433623926 491909335 701081789 2027834347 396808655) = (word 1528922963 140073348 658993027 1052504550 526900197 1604264228 130250300 945523835) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2242873602965827586) 1528922963 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18716332449270189850) 140073348 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2195918268711337843) 658993027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10866276128274933954) 1052504550 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3418520205335580637) 526900197 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16019895150406462875) 1604264228 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2900497673406787507) 130250300 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7161995471363408539) 945523835 2147483647).mpr (by norm_num)
theorem First04Slot3Cell9 : (word 2086347869 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1528922963 140073348 658993027 1052504550 526900197 1604264228 130250300 945523835) = (word 892381464 909370415 1946771716 31811941 875488089 2006615918 1150027781 1571147538) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6740941752472310088) 892381464 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11837640748980004119) 909370415 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-448417965348776820) 1946771716 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8925593899182407850) 31811941 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1755290530886518214) 875488089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10169150590351466050) 2006615918 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-471235924787700435) 1150027781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8507104025739997949) 1571147538 2147483647).mpr (by norm_num)
theorem First04Slot3Cell8 : (word 323636476 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 892381464 909370415 1946771716 31811941 875488089 2006615918 1150027781 1571147538) = (word 354163697 1549372015 1741683000 138766622 2089165851 1071623872 322142113 1759337577) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2644431497368310575) 354163697 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22240608537111462697) 1549372015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (557494538983619728) 1741683000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12966400720493451160) 138766622 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-914085105270187205) 2089165851 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17693456879994805289) 1071623872 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4025275115984532184) 322142113 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11417723328651431592) 1759337577 2147483647).mpr (by norm_num)
theorem First04Slot3Cell7 : (word 55524961 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 354163697 1549372015 1741683000 138766622 2089165851 1071623872 322142113 1759337577) = (word 226340921 1370152063 829407789 145827970 769389680 1108941329 2047915526 1865797406) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5117438300620634555) 226340921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19436774411186750922) 1370152063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1518277976562319008) 829407789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12312263105541653600) 145827970 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3529343365385456992) 769389680 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15265016734166852191) 1108941329 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4295526243091556686) 2047915526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10666562660325610153) 1865797406 2147483647).mpr (by norm_num)
theorem First04Slot3Cell6 : (word 800788684 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 226340921 1370152063 829407789 145827970 769389680 1108941329 2047915526 1865797406) = (word 1294712224 2047261806 962901837 2038414803 1269325952 48254123 916501280 375299910) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4885175178486415484) 1294712224 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23011655881717913141) 2047261806 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-987266504363103587) 962901837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12068099712180993106) 2038414803 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2586398037963057375) 1269325952 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18370032489700875830) 48254123 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2496019060561111783) 916501280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9553956674871602512) 375299910 2147483647).mpr (by norm_num)
theorem First04Slot3Cell5 : (word 1766450543 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1294712224 2047261806 962901837 2038414803 1269325952 48254123 916501280 375299910) = (word 241133435 667131458 1040827539 1526407980 2112017730 380717029 275779707 75661140) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3167477205864698123) 241133435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19913372704019748942) 667131458 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2672959124649099328) 1040827539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12137041802970285244) 1526407980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-313163389191586266) 2112017730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15070653408797382919) 380717029 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1798218279169750140) 275779707 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10304579224404496103) 75661140 2147483647).mpr (by norm_num)
theorem First04Slot3Cell4 : (word 1222887674 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 241133435 667131458 1040827539 1526407980 2112017730 380717029 275779707 75661140) = (word 1631718649 2027262249 398141801 1620510516 152448357 412398366 1934173249 1064948703) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1246676601197021055) 1631718649 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13797379544042260983) 2027262249 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3803688459053847656) 398141801 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8919260325103525678) 1620510516 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (995921867450726930) 152448357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8459834797806974274) 412398366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3059201108328068571) 1934173249 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8244451143672232601) 1064948703 2147483647).mpr (by norm_num)
theorem First04Slot3Cell3 : (word 402100091 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1631718649 2027262249 398141801 1620510516 152448357 412398366 1934173249 1064948703) = (word 685014005 740716811 1660604972 737996196 1578053240 1245782253 1162286299 1149527331) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5276294524593319989) 685014005 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22787942108640075725) 740716811 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-131817855319314059) 1660604972 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12710828537644388150) 737996196 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1318928596212204643) 1578053240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18915463714846977242) 1245782253 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (197072406488992829) 1162286299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10107447412164045156) 1149527331 2147483647).mpr (by norm_num)
theorem First04Slot3Cell2 : (word 1153481814 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 685014005 740716811 1660604972 737996196 1578053240 1245782253 1162286299 1149527331) = (word 1443820967 364012704 838675320 1465411643 2144182791 1073668741 1890242203 1519463663) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1748925148270308872) 1443820967 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21878040449372229852) 364012704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2697312540339182730) 838675320 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12360523058036186050) 1465411643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (597465291730477823) 2144182791 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15868327089805435822) 1073668741 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4487463271831271031) 1890242203 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11024609490297330966) 1519463663 2147483647).mpr (by norm_num)
theorem First04Slot3Cell1 : (word 1716676498 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1443820967 364012704 838675320 1465411643 2144182791 1073668741 1890242203 1519463663) = (word 2018655942 1942157047 1348817856 567662670 527762579 1673974668 321638123 1476941937) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4054770357006164200) 2018655942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26334136863926233866) 1942157047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4086829398562875489) 1348817856 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14826955970437839999) 567662670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2093126582257087872) 527762579 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19321887255454060380) 1673974668 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4164980742676403988) 321638123 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12671267498001535776) 1476941937 2147483647).mpr (by norm_num)
theorem First04Slot3Cell0 : (word 885737397 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2018655942 1942157047 1348817856 567662670 527762579 1673974668 321638123 1476941937) = (word 626687996 533251181 1281875011 1165353945 1455287364 1651310586 649687727 983102198) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6673757679596968322) 626687996 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18403415982471946688) 533251181 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-702844144813744559) 1281875011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13244396918472886832) 1165353945 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3523239565487240267) 1455287364 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17280990828219083972) 1651310586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (991151922368406487) 649687727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11140253998855270138) 983102198 2147483647).mpr (by norm_num)
def First04Slot3Tail29 : List WideExact := []
theorem First04Slot3Horner29 : horner PinnedGamma First04Slot3Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First04Slot3Tail28 : List WideExact := (word 1397473273 823530099 924328148 1784608657 0 0 0 0) :: First04Slot3Tail29
theorem First04Slot3Horner28 : horner PinnedGamma First04Slot3Tail28 = (word 1397473273 823530099 924328148 1784608657 0 0 0 0) := by
  rw [First04Slot3Tail28]
  exact horner_step _ _ _ _ _ First04Slot3Horner29 First04Slot3Cell28
def First04Slot3Tail27 : List WideExact := (word 1279725290 2081504145 252750276 1135796928 0 0 0 0) :: First04Slot3Tail28
theorem First04Slot3Horner27 : horner PinnedGamma First04Slot3Tail27 = (word 501601748 1044850240 507857565 1029455630 1947367736 1390258254 1046147727 2018580265) := by
  rw [First04Slot3Tail27]
  exact horner_step _ _ _ _ _ First04Slot3Horner28 First04Slot3Cell27
def First04Slot3Tail26 : List WideExact := (word 773138958 1162378373 292429134 1394949302 0 0 0 0) :: First04Slot3Tail27
theorem First04Slot3Horner26 : horner PinnedGamma First04Slot3Tail26 = (word 753901838 133671903 1294970932 1390310519 1770812778 1153701033 185425701 227940708) := by
  rw [First04Slot3Tail26]
  exact horner_step _ _ _ _ _ First04Slot3Horner27 First04Slot3Cell26
def First04Slot3Tail25 : List WideExact := (word 1108797346 0 0 0 0 0 0 0) :: First04Slot3Tail26
theorem First04Slot3Horner25 : horner PinnedGamma First04Slot3Tail25 = (word 1653203780 241286016 798922463 777651839 823971152 530683893 1314278650 1241636771) := by
  rw [First04Slot3Tail25]
  exact horner_step _ _ _ _ _ First04Slot3Horner26 First04Slot3Cell25
def First04Slot3Tail24 : List WideExact := (word 1588011443 0 0 0 0 0 0 0) :: First04Slot3Tail25
theorem First04Slot3Horner24 : horner PinnedGamma First04Slot3Tail24 = (word 319482165 270453558 357313164 1762617811 1351028191 1166717131 2093333691 1332497549) := by
  rw [First04Slot3Tail24]
  exact horner_step _ _ _ _ _ First04Slot3Horner25 First04Slot3Cell24
def First04Slot3Tail23 : List WideExact := (word 58817272 0 0 0 0 0 0 0) :: First04Slot3Tail24
theorem First04Slot3Horner23 : horner PinnedGamma First04Slot3Tail23 = (word 1278897638 1222815112 488813338 398710771 899018921 942533926 2005203280 258757602) := by
  rw [First04Slot3Tail23]
  exact horner_step _ _ _ _ _ First04Slot3Horner24 First04Slot3Cell23
def First04Slot3Tail22 : List WideExact := (word 46476393 0 0 0 0 0 0 0) :: First04Slot3Tail23
theorem First04Slot3Horner22 : horner PinnedGamma First04Slot3Tail22 = (word 1830790248 1163557977 533200482 1012072012 1702231194 281011234 812190567 1037931854) := by
  rw [First04Slot3Tail22]
  exact horner_step _ _ _ _ _ First04Slot3Horner23 First04Slot3Cell22
def First04Slot3Tail21 : List WideExact := (word 1542118207 0 0 0 0 0 0 0) :: First04Slot3Tail22
theorem First04Slot3Horner21 : horner PinnedGamma First04Slot3Tail21 = (word 833737299 1486712248 1488792460 1742277436 934078213 1522645711 1873201154 468615278) := by
  rw [First04Slot3Tail21]
  exact horner_step _ _ _ _ _ First04Slot3Horner22 First04Slot3Cell21
def First04Slot3Tail20 : List WideExact := (word 917362966 0 0 0 0 0 0 0) :: First04Slot3Tail21
theorem First04Slot3Horner20 : horner PinnedGamma First04Slot3Tail20 = (word 1498912149 1387319590 46153692 76226417 1253406700 2007077861 910661313 2017624118) := by
  rw [First04Slot3Tail20]
  exact horner_step _ _ _ _ _ First04Slot3Horner21 First04Slot3Cell20
def First04Slot3Tail19 : List WideExact := (word 1538081298 0 0 0 0 0 0 0) :: First04Slot3Tail20
theorem First04Slot3Horner19 : horner PinnedGamma First04Slot3Tail19 = (word 485364477 222651582 1824080122 22503377 1039521450 880190987 567788657 505262678) := by
  rw [First04Slot3Tail19]
  exact horner_step _ _ _ _ _ First04Slot3Horner20 First04Slot3Cell19
def First04Slot3Tail18 : List WideExact := (word 1038563845 0 0 0 0 0 0 0) :: First04Slot3Tail19
theorem First04Slot3Horner18 : horner PinnedGamma First04Slot3Tail18 = (word 1957299979 796249634 1535498193 780295023 153530773 1186986580 32524531 2100796857) := by
  rw [First04Slot3Tail18]
  exact horner_step _ _ _ _ _ First04Slot3Horner19 First04Slot3Cell18
def First04Slot3Tail17 : List WideExact := (word 174682902 0 0 0 0 0 0 0) :: First04Slot3Tail18
theorem First04Slot3Horner17 : horner PinnedGamma First04Slot3Tail17 = (word 1842017874 440327122 750876673 1908750578 1098674785 1786911135 1922788217 465068236) := by
  rw [First04Slot3Tail17]
  exact horner_step _ _ _ _ _ First04Slot3Horner18 First04Slot3Cell17
def First04Slot3Tail16 : List WideExact := (word 1738220096 0 0 0 0 0 0 0) :: First04Slot3Tail17
theorem First04Slot3Horner16 : horner PinnedGamma First04Slot3Tail16 = (word 1134335554 1617775131 17742267 1710457066 19214841 1781652196 2068901279 1537887547) := by
  rw [First04Slot3Tail16]
  exact horner_step _ _ _ _ _ First04Slot3Horner17 First04Slot3Cell16
def First04Slot3Tail15 : List WideExact := (word 552531401 0 0 0 0 0 0 0) :: First04Slot3Tail16
theorem First04Slot3Horner15 : horner PinnedGamma First04Slot3Tail15 = (word 320912587 1448623236 873034994 1166814268 895696917 90198627 677539532 131969529) := by
  rw [First04Slot3Tail15]
  exact horner_step _ _ _ _ _ First04Slot3Horner16 First04Slot3Cell15
def First04Slot3Tail14 : List WideExact := (word 151993893 0 0 0 0 0 0 0) :: First04Slot3Tail15
theorem First04Slot3Horner14 : horner PinnedGamma First04Slot3Tail14 = (word 2143645109 244548420 155678397 1572752255 80104875 2012546604 2071030292 862998663) := by
  rw [First04Slot3Tail14]
  exact horner_step _ _ _ _ _ First04Slot3Horner15 First04Slot3Cell14
def First04Slot3Tail13 : List WideExact := (word 101140237 0 0 0 0 0 0 0) :: First04Slot3Tail14
theorem First04Slot3Horner13 : horner PinnedGamma First04Slot3Tail13 = (word 375426386 2094950674 1542543574 1356151686 1483738512 343887540 2130933230 594115634) := by
  rw [First04Slot3Tail13]
  exact horner_step _ _ _ _ _ First04Slot3Horner14 First04Slot3Cell13
def First04Slot3Tail12 : List WideExact := (word 880707213 0 0 0 0 0 0 0) :: First04Slot3Tail13
theorem First04Slot3Horner12 : horner PinnedGamma First04Slot3Tail12 = (word 138654127 600874136 730732564 1624840770 146855739 1860152275 2141295507 1490653199) := by
  rw [First04Slot3Tail12]
  exact horner_step _ _ _ _ _ First04Slot3Horner13 First04Slot3Cell12
def First04Slot3Tail11 : List WideExact := (word 1415000444 0 0 0 0 0 0 0) :: First04Slot3Tail12
theorem First04Slot3Horner11 : horner PinnedGamma First04Slot3Tail11 = (word 1429987779 1687782450 324856306 433623926 491909335 701081789 2027834347 396808655) := by
  rw [First04Slot3Tail11]
  exact horner_step _ _ _ _ _ First04Slot3Horner12 First04Slot3Cell11
def First04Slot3Tail10 : List WideExact := (word 810563521 0 0 0 0 0 0 0) :: First04Slot3Tail11
theorem First04Slot3Horner10 : horner PinnedGamma First04Slot3Tail10 = (word 1528922963 140073348 658993027 1052504550 526900197 1604264228 130250300 945523835) := by
  rw [First04Slot3Tail10]
  exact horner_step _ _ _ _ _ First04Slot3Horner11 First04Slot3Cell10
def First04Slot3Tail9 : List WideExact := (word 2086347869 0 0 0 0 0 0 0) :: First04Slot3Tail10
theorem First04Slot3Horner9 : horner PinnedGamma First04Slot3Tail9 = (word 892381464 909370415 1946771716 31811941 875488089 2006615918 1150027781 1571147538) := by
  rw [First04Slot3Tail9]
  exact horner_step _ _ _ _ _ First04Slot3Horner10 First04Slot3Cell9
def First04Slot3Tail8 : List WideExact := (word 323636476 0 0 0 0 0 0 0) :: First04Slot3Tail9
theorem First04Slot3Horner8 : horner PinnedGamma First04Slot3Tail8 = (word 354163697 1549372015 1741683000 138766622 2089165851 1071623872 322142113 1759337577) := by
  rw [First04Slot3Tail8]
  exact horner_step _ _ _ _ _ First04Slot3Horner9 First04Slot3Cell8
def First04Slot3Tail7 : List WideExact := (word 55524961 0 0 0 0 0 0 0) :: First04Slot3Tail8
theorem First04Slot3Horner7 : horner PinnedGamma First04Slot3Tail7 = (word 226340921 1370152063 829407789 145827970 769389680 1108941329 2047915526 1865797406) := by
  rw [First04Slot3Tail7]
  exact horner_step _ _ _ _ _ First04Slot3Horner8 First04Slot3Cell7
def First04Slot3Tail6 : List WideExact := (word 800788684 0 0 0 0 0 0 0) :: First04Slot3Tail7
theorem First04Slot3Horner6 : horner PinnedGamma First04Slot3Tail6 = (word 1294712224 2047261806 962901837 2038414803 1269325952 48254123 916501280 375299910) := by
  rw [First04Slot3Tail6]
  exact horner_step _ _ _ _ _ First04Slot3Horner7 First04Slot3Cell6
def First04Slot3Tail5 : List WideExact := (word 1766450543 0 0 0 0 0 0 0) :: First04Slot3Tail6
theorem First04Slot3Horner5 : horner PinnedGamma First04Slot3Tail5 = (word 241133435 667131458 1040827539 1526407980 2112017730 380717029 275779707 75661140) := by
  rw [First04Slot3Tail5]
  exact horner_step _ _ _ _ _ First04Slot3Horner6 First04Slot3Cell5
def First04Slot3Tail4 : List WideExact := (word 1222887674 0 0 0 0 0 0 0) :: First04Slot3Tail5
theorem First04Slot3Horner4 : horner PinnedGamma First04Slot3Tail4 = (word 1631718649 2027262249 398141801 1620510516 152448357 412398366 1934173249 1064948703) := by
  rw [First04Slot3Tail4]
  exact horner_step _ _ _ _ _ First04Slot3Horner5 First04Slot3Cell4
def First04Slot3Tail3 : List WideExact := (word 402100091 0 0 0 0 0 0 0) :: First04Slot3Tail4
theorem First04Slot3Horner3 : horner PinnedGamma First04Slot3Tail3 = (word 685014005 740716811 1660604972 737996196 1578053240 1245782253 1162286299 1149527331) := by
  rw [First04Slot3Tail3]
  exact horner_step _ _ _ _ _ First04Slot3Horner4 First04Slot3Cell3
def First04Slot3Tail2 : List WideExact := (word 1153481814 0 0 0 0 0 0 0) :: First04Slot3Tail3
theorem First04Slot3Horner2 : horner PinnedGamma First04Slot3Tail2 = (word 1443820967 364012704 838675320 1465411643 2144182791 1073668741 1890242203 1519463663) := by
  rw [First04Slot3Tail2]
  exact horner_step _ _ _ _ _ First04Slot3Horner3 First04Slot3Cell2
def First04Slot3Tail1 : List WideExact := (word 1716676498 0 0 0 0 0 0 0) :: First04Slot3Tail2
theorem First04Slot3Horner1 : horner PinnedGamma First04Slot3Tail1 = (word 2018655942 1942157047 1348817856 567662670 527762579 1673974668 321638123 1476941937) := by
  rw [First04Slot3Tail1]
  exact horner_step _ _ _ _ _ First04Slot3Horner2 First04Slot3Cell1
def First04Slot3Tail0 : List WideExact := (word 885737397 0 0 0 0 0 0 0) :: First04Slot3Tail1
theorem First04Slot3Horner0 : horner PinnedGamma First04Slot3Tail0 = (word 626687996 533251181 1281875011 1165353945 1455287364 1651310586 649687727 983102198) := by
  rw [First04Slot3Tail0]
  exact horner_step _ _ _ _ _ First04Slot3Horner1 First04Slot3Cell0
theorem First04Slot3Spine : List.ofFn First04Slot3 = First04Slot3Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First04Slot3Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨208154,by omega⟩ : Fin 262144) 3) = (word 626687996 533251181 1281875011 1165353945 1455287364 1651310586 649687727 983102198) := by
  rw [first_batched_horner,First04Word3,First04Slot3Spine,First04Slot3Horner0]
#print axioms First04Slot3Actual
end AspisRefine.PinnedArithmetic
