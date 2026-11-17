import AspisPinnedFirst05Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First05Slot3Cell28 : (word 1140765513 579755738 943198924 370702440 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1140765513 579755738 943198924 370702440 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First05Slot3Cell27 : (word 1112870911 1026318092 730589843 1013862668 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1140765513 579755738 943198924 370702440 0 0 0 0) = (word 820548792 516017852 1720013250 113565074 1454118264 408329094 374670008 379515828) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2024377056107201614) 820548792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5927914722983243946) 516017852 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2325569536943269738) 1720013250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3315142176106700052) 113565074 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1782498824606100223) 1454118264 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4881929982359005341) 408329094 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1927435016008483545) 374670008 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3169051653448498259) 379515828 2147483647).mpr (by norm_num)
theorem First05Slot3Cell26 : (word 1029946699 2095474265 1854946689 1748696271 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 820548792 516017852 1720013250 113565074 1454118264 408329094 374670008 379515828) = (word 1522166501 2040600742 536932387 1988409889 585429530 1830266655 74964740 1479261317) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4158902289266615219) 1522166501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13335820469341545605) 2040600742 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5256105714222239625) 536932387 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7330897840086683811) 1988409889 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3658889806644443216) 585429530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9269092985584404786) 1830266655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5918983557097649828) 74964740 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6507336566020396098) 1479261317 2147483647).mpr (by norm_num)
theorem First05Slot3Cell25 : (word 575037860 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1522166501 2040600742 536932387 1988409889 585429530 1830266655 74964740 1479261317) = (word 985812165 205872028 410066186 744775307 1655603104 212719645 1298923834 401004874) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-15126049468239619972) 985812165 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17642164322414771619) 205872028 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4327592651134172616) 410066186 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14227884902279097001) 744775307 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8479358359847831900) 1655603104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16235194837191612602) 212719645 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3688121122382303623) 1298923834 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12734629251038436765) 401004874 2147483647).mpr (by norm_num)
theorem First05Slot3Cell24 : (word 1236510693 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 985812165 205872028 410066186 744775307 1655603104 212719645 1298923834 401004874) = (word 156465855 1193388156 76742227 805204252 1796164222 985886716 953956881 6384722) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2124866514742502674) 156465855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14965843990601986263) 1193388156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5075959630659592586) 76742227 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8163092973826616700) 805204252 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4686583513174711486) 1796164222 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10550029077089155297) 985886716 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4276543880275004944) 953956881 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6292146788878845947) 6384722 2147483647).mpr (by norm_num)
theorem First05Slot3Cell23 : (word 718201576 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 156465855 1193388156 76742227 805204252 1796164222 985886716 953956881 6384722) = (word 690379053 1229760551 1080791254 882685341 217829161 56356906 2146891892 2075107615) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-822227719881711440) 690379053 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12829820695063252032) 1229760551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1678348139390971739) 1080791254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9664654604068795723) 882685341 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1092085360595047286) 217829161 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9856863643156002211) 56356906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1834750568468990109) 2146891892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6798602483783214910) 2075107615 2147483647).mpr (by norm_num)
theorem First05Slot3Cell22 : (word 345833465 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 690379053 1229760551 1080791254 882685341 217829161 56356906 2146891892 2075107615) = (word 1696958731 97272463 2055126867 21167709 1638748872 279625398 159150398 1528353853) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5754533767354125057) 1696958731 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24910986502035541519) 97272463 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-113511362140484789) 2055126867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10850244395167080134) 21167709 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2713469966451101721) 1638748872 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18871631957737847843) 279625398 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2277996132581920362) 159150398 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9707479407922842126) 1528353853 2147483647).mpr (by norm_num)
theorem First05Slot3Cell21 : (word 202384476 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1696958731 97272463 2055126867 21167709 1638748872 279625398 159150398 1528353853) = (word 602312115 2092808027 1836304627 635775516 26148149 1874197494 1153008583 1890649212) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (751452769760258323) 602312115 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16427883974724326521) 2092808027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6105355289395896415) 1836304627 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8438828931186666931) 635775516 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2471057824302043445) 26148149 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12183244239673414600) 1874197494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6714869565728849712) 1153008583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8289247075701252067) 1890649212 2147483647).mpr (by norm_num)
theorem First05Slot3Cell20 : (word 1201991655 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 602312115 2092808027 1836304627 635775516 26148149 1874197494 1153008583 1890649212) = (word 473670748 1199877225 1675885245 1273299989 1564511553 1868802704 1856710729 1337804311) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8703798929314031004) 473670748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23979735010652612738) 1199877225 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3723523991948937874) 1675885245 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14112547945583826151) 1273299989 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6612516944752324732) 1564511553 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19950971076546362770) 1868802704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (569348769089171689) 1856710729 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12668276347347386789) 1337804311 2147483647).mpr (by norm_num)
theorem First05Slot3Cell19 : (word 1605363419 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 473670748 1199877225 1675885245 1273299989 1564511553 1868802704 1856710729 1337804311) = (word 44281027 2067201604 838620173 112328210 2048049790 1923999517 1047433241 1370892691) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4494970185531892761) 44281027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28326762321350049215) 2067201604 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (887376572759876472) 838620173 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16252305707617643057) 112328210 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-973678002001336201) 2048049790 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20747888516255402430) 1923999517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3528531279081297687) 1047433241 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14251927268676083938) 1370892691 2147483647).mpr (by norm_num)
theorem First05Slot3Cell18 : (word 574965901 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 44281027 2067201604 838620173 112328210 2048049790 1923999517 1047433241 1370892691) = (word 2083053395 673119764 478044880 626279270 1178470969 768145966 1856930621 912461260) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5616891799045977601) 2083053395 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20250593388259041094) 673119764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-735306811948200419) 478044880 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14540046838087746627) 626279270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3568303421322142633) 1178470969 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17080761801436749170) 768145966 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2515286682066899819) 1856930621 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10888544253654027052) 912461260 2147483647).mpr (by norm_num)
theorem First05Slot3Cell17 : (word 1084484403 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2083053395 673119764 478044880 626279270 1178470969 768145966 1856930621 912461260) = (word 479624340 1837970746 338056055 479354770 1114889404 551497793 1111863135 1100255856) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1195246732194725744) 479624340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20476310941678978198) 1837970746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4528805736392899025) 338056055 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11647853136034883106) 479354770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4879784258207672544) 1114889404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16713305532932031124) 551497793 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4233642416353302701) 1111863135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8651639145115089537) 1100255856 2147483647).mpr (by norm_num)
theorem First05Slot3Cell16 : (word 762597697 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 479624340 1837970746 338056055 479354770 1114889404 551497793 1111863135 1100255856) = (word 1616889456 1205462523 1859542344 998356279 443716340 60047682 282829687 1503046428) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4416345582814901181) 1616889456 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16177043478547076941) 1205462523 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-83599185023574191) 1859542344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10200817071816739596) 998356279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2442338182843568581) 443716340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13729849936667725235) 60047682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1382884363342554998) 282829687 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7466854921918708000) 1503046428 2147483647).mpr (by norm_num)
theorem First05Slot3Cell15 : (word 1099572358 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1616889456 1205462523 1859542344 998356279 443716340 60047682 282829687 1503046428) = (word 1285527175 1575384613 729976533 1725631473 629070156 486290901 261212619 1934621838) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4566266239791604624) 1285527175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17927687822434538484) 1575384613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1911113339635189739) 729976533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9226276535982778543) 1725631473 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2296048343186849560) 629070156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14037798862293018225) 486290901 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2665076233239873629) 261212619 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9380326331443888730) 1934621838 2147483647).mpr (by norm_num)
theorem First05Slot3Cell14 : (word 2114483383 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1285527175 1575384613 729976533 1725631473 629070156 486290901 261212619 1934621838) = (word 1465328908 1236303949 313745734 1896713899 651822254 1168930170 1998593672 1405853248) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13330332764649235685) 1465328908 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17676190338543492446) 1236303949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2166389066217259000) 313745734 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11128571364459171142) 1896713899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7538156367596234946) 651822254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14865555080480970316) 1168930170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1680107522418933679) 1998593672 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10675711721885933503) 1405853248 2147483647).mpr (by norm_num)
theorem First05Slot3Cell13 : (word 2005807672 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1465328908 1236303949 313745734 1896713899 651822254 1168930170 1998593672 1405853248) = (word 230493379 1316036359 1581384237 116042297 1988677266 748610032 1615280689 1151027730) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8312690463212157789) 230493379 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24691477437891845937) 1316036359 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-683643040107358816) 1581384237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14350619680192553236) 116042297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1951232269927504538) 1988677266 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19679792797602646876) 748610032 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-248282602280361570) 1615280689 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12112275088442418694) 1151027730 2147483647).mpr (by norm_num)
theorem First05Slot3Cell12 : (word 1005978198 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 230493379 1316036359 1581384237 116042297 1988677266 748610032 1615280689 1151027730) = (word 573244097 1158129197 524031334 871217154 1144855005 993376426 1894714568 575852922) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1466735218419645167) 573244097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23049735844688915687) 1158129197 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3924087975957349107) 524031334 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12323475489902700715) 871217154 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1763516507671400454) 1144855005 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16820678143765880153) 993376426 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6456364779353919913) 1894714568 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9792569265332055486) 575852922 2147483647).mpr (by norm_num)
theorem First05Slot3Cell11 : (word 2089398972 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 573244097 1158129197 524031334 871217154 1144855005 993376426 1894714568 575852922) = (word 436430733 219900150 1103699105 1103883117 510282603 2069500986 2029745425 1053890398) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-612450372056571830) 436430733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20101716425392791494) 219900150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1630044828396614236) 1103699105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11572433568958829922) 1103883117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1691218920997484063) 510282603 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15291226347837284742) 2069500986 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2704693103522575609) 2029745425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8805833420873130414) 1053890398 2147483647).mpr (by norm_num)
theorem First05Slot3Cell10 : (word 1668723524 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 436430733 219900150 1103699105 1103883117 510282603 2069500986 2029745425 1053890398) = (word 2023854546 102552658 1448342127 81288635 1437480370 731318235 833711012 240813857) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3956528353154800390) 2023854546 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23212912957633800603) 102552658 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-759634918775358898) 1448342127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12647646329687600913) 81288635 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-57871813811017238) 1437480370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16875958981077508424) 731318235 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1604900225571744547) 833711012 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11401502461876632309) 240813857 2147483647).mpr (by norm_num)
theorem First05Slot3Cell9 : (word 1713499899 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2023854546 102552658 1448342127 81288635 1437480370 731318235 833711012 240813857) = (word 297599270 878201638 292697690 195032791 290650655 1250122216 375299457 898322145) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (6984775666942029880) 297599270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15100533035050241423) 878201638 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7411606160097908039) 292697690 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8719182390433313397) 195032791 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7815526739364696523) 290650655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11518397026506127299) 1250122216 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6908658068349625774) 375299457 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6974356435517277804) 898322145 2147483647).mpr (by norm_num)
theorem First05Slot3Cell8 : (word 489845640 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 297599270 878201638 292697690 195032791 290650655 1250122216 375299457 898322145) = (word 1099167518 514420620 1575573567 457242023 516499216 235397558 2105501174 465040550) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5764375054145925052) 1099167518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8904795821191532109) 514420620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2518486536642607981) 1575573567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6769319481054203198) 457242023 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3681303863312882743) 516499216 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8342616898134476280) 235397558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-801062617857963423) 2105501174 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5511019852774624750) 465040550 2147483647).mpr (by norm_num)
theorem First05Slot3Cell7 : (word 190499404 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1099167518 514420620 1575573567 457242023 516499216 235397558 2105501174 465040550) = (word 1218933212 1968393635 2019964634 1650736163 11709901 1253048749 456037342 1779777649) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (6300109895677671607) 1218933212 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21347670848399407759) 1968393635 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5177143830779290901) 2019964634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9026229453413221479) 1650736163 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6177843660352812452) 11709901 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14971116930598425244) 1253048749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6228983464852126962) 456037342 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7575511888869589142) 1779777649 2147483647).mpr (by norm_num)
theorem First05Slot3Cell6 : (word 620273812 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1218933212 1968393635 2019964634 1650736163 11709901 1253048749 456037342 1779777649) = (word 599388602 1434843017 756080298 1610428382 1363640492 2111480952 1634093851 555983891) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11027488711845808422) 599388602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22838939264640453378) 1434843017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2800720162032111881) 756080298 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13486710727308236789) 1610428382 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7375613084829850950) 1363640492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18434252590795679317) 2111480952 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-455097692070611715) 1634093851 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13438847584959652534) 555983891 2147483647).mpr (by norm_num)
theorem First05Slot3Cell5 : (word 32659699 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 599388602 1434843017 756080298 1610428382 1363640492 2111480952 1634093851 555983891) = (word 485690326 1000680928 602124601 656550152 1057955711 1091019790 1596886878 1917354811) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4990005093887432133) 485690326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23148875120732440399) 1000680928 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-421324507696504310) 602124601 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15458862083152565939) 656550152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-864301365155046778) 1057955711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17806937155089055244) 1091019790 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (915762233555004818) 1596886878 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12679312169752106174) 1917354811 2147483647).mpr (by norm_num)
theorem First05Slot3Cell4 : (word 237773185 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 485690326 1000680928 602124601 656550152 1057955711 1091019790 1596886878 1917354811) = (word 2092175923 1452736871 745788340 646506497 263843820 117990241 529577170 1672555675) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7609183816549756175) 2092175923 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21395892593177135995) 1452736871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-897517418453331359) 745788340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11939288857048459284) 646506497 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3373014027485010765) 263843820 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16944016806719121495) 117990241 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1411285133321104414) 529577170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10011290520972864826) 1672555675 2147483647).mpr (by norm_num)
theorem First05Slot3Cell3 : (word 1411306613 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2092175923 1452736871 745788340 646506497 263843820 117990241 529577170 1672555675) = (word 927078746 40314756 2018216567 152319190 41732144 1590838276 1421594188 923875914) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6063515555647850521) 927078746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15455149706080925173) 40314756 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (741871721345464747) 2018216567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9035260200471024196) 152319190 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2561255496072587060) 41732144 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14295767093135063846) 1590838276 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1014047133211726159) 1421594188 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7692738523472660589) 923875914 2147483647).mpr (by norm_num)
theorem First05Slot3Cell2 : (word 74136256 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 927078746 40314756 2018216567 152319190 41732144 1590838276 1421594188 923875914) = (word 602368704 1060968305 416540553 1546312490 1503503012 929710702 1002668602 147713968) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1773443067751061658) 602368704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19582482424014516071) 1060968305 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1673501253103056509) 416540553 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9436430866046843752) 1546312490 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2480601326858528541) 1503503012 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14323859582338276767) 929710702 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4344293274239857355) 1002668602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9052550774571905471) 147713968 2147483647).mpr (by norm_num)
theorem First05Slot3Cell1 : (word 937347304 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 602368704 1060968305 416540553 1546312490 1503503012 929710702 1002668602 147713968) = (word 1180908915 307688838 281014123 374932072 544884884 809129905 1219982721 665407302) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2669112876136370818) 1180908915 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16038038781029373674) 307688838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1669717004529426913) 281014123 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10821060788542816125) 374932072 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (616386313278363752) 544884884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11758818162628028940) 809129905 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1277703862244922296) 1219982721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8829813021750966002) 665407302 2147483647).mpr (by norm_num)
theorem First05Slot3Cell0 : (word 539384834 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1180908915 307688838 281014123 374932072 544884884 809129905 1219982721 665407302) = (word 425943377 747970243 935570416 203917173 646720144 210412236 986880369 1431862551) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-379389127966385633) 425943377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13005625463397849049) 747970243 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1723493285649810410) 935570416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7514544521612720792) 203917173 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2250471100726483834) 646720144 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10700619513781168456) 210412236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1983319428095689835) 986880369 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5755571614969803087) 1431862551 2147483647).mpr (by norm_num)
def First05Slot3Tail29 : List WideExact := []
theorem First05Slot3Horner29 : horner PinnedGamma First05Slot3Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First05Slot3Tail28 : List WideExact := (word 1140765513 579755738 943198924 370702440 0 0 0 0) :: First05Slot3Tail29
theorem First05Slot3Horner28 : horner PinnedGamma First05Slot3Tail28 = (word 1140765513 579755738 943198924 370702440 0 0 0 0) := by
  rw [First05Slot3Tail28]
  exact horner_step _ _ _ _ _ First05Slot3Horner29 First05Slot3Cell28
def First05Slot3Tail27 : List WideExact := (word 1112870911 1026318092 730589843 1013862668 0 0 0 0) :: First05Slot3Tail28
theorem First05Slot3Horner27 : horner PinnedGamma First05Slot3Tail27 = (word 820548792 516017852 1720013250 113565074 1454118264 408329094 374670008 379515828) := by
  rw [First05Slot3Tail27]
  exact horner_step _ _ _ _ _ First05Slot3Horner28 First05Slot3Cell27
def First05Slot3Tail26 : List WideExact := (word 1029946699 2095474265 1854946689 1748696271 0 0 0 0) :: First05Slot3Tail27
theorem First05Slot3Horner26 : horner PinnedGamma First05Slot3Tail26 = (word 1522166501 2040600742 536932387 1988409889 585429530 1830266655 74964740 1479261317) := by
  rw [First05Slot3Tail26]
  exact horner_step _ _ _ _ _ First05Slot3Horner27 First05Slot3Cell26
def First05Slot3Tail25 : List WideExact := (word 575037860 0 0 0 0 0 0 0) :: First05Slot3Tail26
theorem First05Slot3Horner25 : horner PinnedGamma First05Slot3Tail25 = (word 985812165 205872028 410066186 744775307 1655603104 212719645 1298923834 401004874) := by
  rw [First05Slot3Tail25]
  exact horner_step _ _ _ _ _ First05Slot3Horner26 First05Slot3Cell25
def First05Slot3Tail24 : List WideExact := (word 1236510693 0 0 0 0 0 0 0) :: First05Slot3Tail25
theorem First05Slot3Horner24 : horner PinnedGamma First05Slot3Tail24 = (word 156465855 1193388156 76742227 805204252 1796164222 985886716 953956881 6384722) := by
  rw [First05Slot3Tail24]
  exact horner_step _ _ _ _ _ First05Slot3Horner25 First05Slot3Cell24
def First05Slot3Tail23 : List WideExact := (word 718201576 0 0 0 0 0 0 0) :: First05Slot3Tail24
theorem First05Slot3Horner23 : horner PinnedGamma First05Slot3Tail23 = (word 690379053 1229760551 1080791254 882685341 217829161 56356906 2146891892 2075107615) := by
  rw [First05Slot3Tail23]
  exact horner_step _ _ _ _ _ First05Slot3Horner24 First05Slot3Cell23
def First05Slot3Tail22 : List WideExact := (word 345833465 0 0 0 0 0 0 0) :: First05Slot3Tail23
theorem First05Slot3Horner22 : horner PinnedGamma First05Slot3Tail22 = (word 1696958731 97272463 2055126867 21167709 1638748872 279625398 159150398 1528353853) := by
  rw [First05Slot3Tail22]
  exact horner_step _ _ _ _ _ First05Slot3Horner23 First05Slot3Cell22
def First05Slot3Tail21 : List WideExact := (word 202384476 0 0 0 0 0 0 0) :: First05Slot3Tail22
theorem First05Slot3Horner21 : horner PinnedGamma First05Slot3Tail21 = (word 602312115 2092808027 1836304627 635775516 26148149 1874197494 1153008583 1890649212) := by
  rw [First05Slot3Tail21]
  exact horner_step _ _ _ _ _ First05Slot3Horner22 First05Slot3Cell21
def First05Slot3Tail20 : List WideExact := (word 1201991655 0 0 0 0 0 0 0) :: First05Slot3Tail21
theorem First05Slot3Horner20 : horner PinnedGamma First05Slot3Tail20 = (word 473670748 1199877225 1675885245 1273299989 1564511553 1868802704 1856710729 1337804311) := by
  rw [First05Slot3Tail20]
  exact horner_step _ _ _ _ _ First05Slot3Horner21 First05Slot3Cell20
def First05Slot3Tail19 : List WideExact := (word 1605363419 0 0 0 0 0 0 0) :: First05Slot3Tail20
theorem First05Slot3Horner19 : horner PinnedGamma First05Slot3Tail19 = (word 44281027 2067201604 838620173 112328210 2048049790 1923999517 1047433241 1370892691) := by
  rw [First05Slot3Tail19]
  exact horner_step _ _ _ _ _ First05Slot3Horner20 First05Slot3Cell19
def First05Slot3Tail18 : List WideExact := (word 574965901 0 0 0 0 0 0 0) :: First05Slot3Tail19
theorem First05Slot3Horner18 : horner PinnedGamma First05Slot3Tail18 = (word 2083053395 673119764 478044880 626279270 1178470969 768145966 1856930621 912461260) := by
  rw [First05Slot3Tail18]
  exact horner_step _ _ _ _ _ First05Slot3Horner19 First05Slot3Cell18
def First05Slot3Tail17 : List WideExact := (word 1084484403 0 0 0 0 0 0 0) :: First05Slot3Tail18
theorem First05Slot3Horner17 : horner PinnedGamma First05Slot3Tail17 = (word 479624340 1837970746 338056055 479354770 1114889404 551497793 1111863135 1100255856) := by
  rw [First05Slot3Tail17]
  exact horner_step _ _ _ _ _ First05Slot3Horner18 First05Slot3Cell17
def First05Slot3Tail16 : List WideExact := (word 762597697 0 0 0 0 0 0 0) :: First05Slot3Tail17
theorem First05Slot3Horner16 : horner PinnedGamma First05Slot3Tail16 = (word 1616889456 1205462523 1859542344 998356279 443716340 60047682 282829687 1503046428) := by
  rw [First05Slot3Tail16]
  exact horner_step _ _ _ _ _ First05Slot3Horner17 First05Slot3Cell16
def First05Slot3Tail15 : List WideExact := (word 1099572358 0 0 0 0 0 0 0) :: First05Slot3Tail16
theorem First05Slot3Horner15 : horner PinnedGamma First05Slot3Tail15 = (word 1285527175 1575384613 729976533 1725631473 629070156 486290901 261212619 1934621838) := by
  rw [First05Slot3Tail15]
  exact horner_step _ _ _ _ _ First05Slot3Horner16 First05Slot3Cell15
def First05Slot3Tail14 : List WideExact := (word 2114483383 0 0 0 0 0 0 0) :: First05Slot3Tail15
theorem First05Slot3Horner14 : horner PinnedGamma First05Slot3Tail14 = (word 1465328908 1236303949 313745734 1896713899 651822254 1168930170 1998593672 1405853248) := by
  rw [First05Slot3Tail14]
  exact horner_step _ _ _ _ _ First05Slot3Horner15 First05Slot3Cell14
def First05Slot3Tail13 : List WideExact := (word 2005807672 0 0 0 0 0 0 0) :: First05Slot3Tail14
theorem First05Slot3Horner13 : horner PinnedGamma First05Slot3Tail13 = (word 230493379 1316036359 1581384237 116042297 1988677266 748610032 1615280689 1151027730) := by
  rw [First05Slot3Tail13]
  exact horner_step _ _ _ _ _ First05Slot3Horner14 First05Slot3Cell13
def First05Slot3Tail12 : List WideExact := (word 1005978198 0 0 0 0 0 0 0) :: First05Slot3Tail13
theorem First05Slot3Horner12 : horner PinnedGamma First05Slot3Tail12 = (word 573244097 1158129197 524031334 871217154 1144855005 993376426 1894714568 575852922) := by
  rw [First05Slot3Tail12]
  exact horner_step _ _ _ _ _ First05Slot3Horner13 First05Slot3Cell12
def First05Slot3Tail11 : List WideExact := (word 2089398972 0 0 0 0 0 0 0) :: First05Slot3Tail12
theorem First05Slot3Horner11 : horner PinnedGamma First05Slot3Tail11 = (word 436430733 219900150 1103699105 1103883117 510282603 2069500986 2029745425 1053890398) := by
  rw [First05Slot3Tail11]
  exact horner_step _ _ _ _ _ First05Slot3Horner12 First05Slot3Cell11
def First05Slot3Tail10 : List WideExact := (word 1668723524 0 0 0 0 0 0 0) :: First05Slot3Tail11
theorem First05Slot3Horner10 : horner PinnedGamma First05Slot3Tail10 = (word 2023854546 102552658 1448342127 81288635 1437480370 731318235 833711012 240813857) := by
  rw [First05Slot3Tail10]
  exact horner_step _ _ _ _ _ First05Slot3Horner11 First05Slot3Cell10
def First05Slot3Tail9 : List WideExact := (word 1713499899 0 0 0 0 0 0 0) :: First05Slot3Tail10
theorem First05Slot3Horner9 : horner PinnedGamma First05Slot3Tail9 = (word 297599270 878201638 292697690 195032791 290650655 1250122216 375299457 898322145) := by
  rw [First05Slot3Tail9]
  exact horner_step _ _ _ _ _ First05Slot3Horner10 First05Slot3Cell9
def First05Slot3Tail8 : List WideExact := (word 489845640 0 0 0 0 0 0 0) :: First05Slot3Tail9
theorem First05Slot3Horner8 : horner PinnedGamma First05Slot3Tail8 = (word 1099167518 514420620 1575573567 457242023 516499216 235397558 2105501174 465040550) := by
  rw [First05Slot3Tail8]
  exact horner_step _ _ _ _ _ First05Slot3Horner9 First05Slot3Cell8
def First05Slot3Tail7 : List WideExact := (word 190499404 0 0 0 0 0 0 0) :: First05Slot3Tail8
theorem First05Slot3Horner7 : horner PinnedGamma First05Slot3Tail7 = (word 1218933212 1968393635 2019964634 1650736163 11709901 1253048749 456037342 1779777649) := by
  rw [First05Slot3Tail7]
  exact horner_step _ _ _ _ _ First05Slot3Horner8 First05Slot3Cell7
def First05Slot3Tail6 : List WideExact := (word 620273812 0 0 0 0 0 0 0) :: First05Slot3Tail7
theorem First05Slot3Horner6 : horner PinnedGamma First05Slot3Tail6 = (word 599388602 1434843017 756080298 1610428382 1363640492 2111480952 1634093851 555983891) := by
  rw [First05Slot3Tail6]
  exact horner_step _ _ _ _ _ First05Slot3Horner7 First05Slot3Cell6
def First05Slot3Tail5 : List WideExact := (word 32659699 0 0 0 0 0 0 0) :: First05Slot3Tail6
theorem First05Slot3Horner5 : horner PinnedGamma First05Slot3Tail5 = (word 485690326 1000680928 602124601 656550152 1057955711 1091019790 1596886878 1917354811) := by
  rw [First05Slot3Tail5]
  exact horner_step _ _ _ _ _ First05Slot3Horner6 First05Slot3Cell5
def First05Slot3Tail4 : List WideExact := (word 237773185 0 0 0 0 0 0 0) :: First05Slot3Tail5
theorem First05Slot3Horner4 : horner PinnedGamma First05Slot3Tail4 = (word 2092175923 1452736871 745788340 646506497 263843820 117990241 529577170 1672555675) := by
  rw [First05Slot3Tail4]
  exact horner_step _ _ _ _ _ First05Slot3Horner5 First05Slot3Cell4
def First05Slot3Tail3 : List WideExact := (word 1411306613 0 0 0 0 0 0 0) :: First05Slot3Tail4
theorem First05Slot3Horner3 : horner PinnedGamma First05Slot3Tail3 = (word 927078746 40314756 2018216567 152319190 41732144 1590838276 1421594188 923875914) := by
  rw [First05Slot3Tail3]
  exact horner_step _ _ _ _ _ First05Slot3Horner4 First05Slot3Cell3
def First05Slot3Tail2 : List WideExact := (word 74136256 0 0 0 0 0 0 0) :: First05Slot3Tail3
theorem First05Slot3Horner2 : horner PinnedGamma First05Slot3Tail2 = (word 602368704 1060968305 416540553 1546312490 1503503012 929710702 1002668602 147713968) := by
  rw [First05Slot3Tail2]
  exact horner_step _ _ _ _ _ First05Slot3Horner3 First05Slot3Cell2
def First05Slot3Tail1 : List WideExact := (word 937347304 0 0 0 0 0 0 0) :: First05Slot3Tail2
theorem First05Slot3Horner1 : horner PinnedGamma First05Slot3Tail1 = (word 1180908915 307688838 281014123 374932072 544884884 809129905 1219982721 665407302) := by
  rw [First05Slot3Tail1]
  exact horner_step _ _ _ _ _ First05Slot3Horner2 First05Slot3Cell1
def First05Slot3Tail0 : List WideExact := (word 539384834 0 0 0 0 0 0 0) :: First05Slot3Tail1
theorem First05Slot3Horner0 : horner PinnedGamma First05Slot3Tail0 = (word 425943377 747970243 935570416 203917173 646720144 210412236 986880369 1431862551) := by
  rw [First05Slot3Tail0]
  exact horner_step _ _ _ _ _ First05Slot3Horner1 First05Slot3Cell0
theorem First05Slot3Spine : List.ofFn First05Slot3 = First05Slot3Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First05Slot3Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨79656,by omega⟩ : Fin 262144) 3) = (word 425943377 747970243 935570416 203917173 646720144 210412236 986880369 1431862551) := by
  rw [first_batched_horner,First05Word3,First05Slot3Spine,First05Slot3Horner0]
#print axioms First05Slot3Actual
end AspisRefine.PinnedArithmetic
