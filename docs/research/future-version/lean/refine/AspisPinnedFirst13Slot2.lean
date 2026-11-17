import AspisPinnedFirst13Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First13Slot2Cell28 : (word 985339812 91560348 1325728475 560590049 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 985339812 91560348 1325728475 560590049 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First13Slot2Cell27 : (word 865790568 398939727 1551860808 653327456 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 985339812 91560348 1325728475 560590049 0 0 0 0) = (word 1964060835 878850137 1825315053 1703852443 464353475 1022452110 746975025 1987094575) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2475734646191163789) 1964060835 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6895495192392941480) 878850137 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2882058107050907589) 1825315053 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2963490935931788031) 1703852443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2302429482415667694) 464353475 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4454582740822371008) 1022452110 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2521711821032265756) 746975025 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3728534263938929630) 1987094575 2147483647).mpr (by norm_num)
theorem First13Slot2Cell26 : (word 792485221 1018849009 708243942 2105223550 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1964060835 878850137 1825315053 1703852443 464353475 1022452110 746975025 1987094575) = (word 2123254496 933935842 312384607 89912887 444194912 1254354847 4423329 2042008128) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9206347596126923876) 2123254496 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23960918412926790188) 933935842 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (345578257108115759) 312384607 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13204702629950318603) 89912887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3638423676573553026) 444194912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18668825692591485823) 1254354847 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1274890279494671032) 4423329 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13355380493429170853) 2042008128 2147483647).mpr (by norm_num)
theorem First13Slot2Cell25 : (word 1694830144 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2123254496 933935842 312384607 89912887 444194912 1254354847 4423329 2042008128) = (word 1687975471 2147370363 1158049617 1957107195 1993032569 1452728092 413207482 1845875203) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9586456754746534541) 1687975471 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11611250949682061065) 2147370363 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1390714093721088635) 1158049617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9199375708647954187) 1957107195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4468360028665880826) 1993032569 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12789278980727215144) 1452728092 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-534833471194315739) 413207482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7597931302530270587) 1845875203 2147483647).mpr (by norm_num)
theorem First13Slot2Cell24 : (word 1116901779 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1687975471 2147370363 1158049617 1957107195 1993032569 1452728092 413207482 1845875203) = (word 392470734 200415836 1206379134 1514769041 1459100127 615047874 2037954819 1005413189) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12408616394834499955) 392470734 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24606359006144587788) 200415836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-49825304485959118) 1206379134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17389400670928530176) 1514769041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5829137605039317654) 1459100127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20422074471424545198) 615047874 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (512572033242934763) 2037954819 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15256158643192323161) 1005413189 2147483647).mpr (by norm_num)
theorem First13Slot2Cell23 : (word 1895248992 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 392470734 200415836 1206379134 1514769041 1459100127 615047874 2037954819 1005413189) = (word 1338875158 1067077899 804807771 1147771946 965315780 736147550 328184817 1863944157) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1578792781518758802) 1338875158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24473704380880793623) 1067077899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3276926060327104147) 804807771 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11694514511788840494) 1147771946 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2063383822514541429) 965315780 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16069675497660534504) 736147550 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4088578151458053019) 328184817 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10791894496066961952) 1863944157 2147483647).mpr (by norm_num)
theorem First13Slot2Cell22 : (word 76332752 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1338875158 1067077899 804807771 1147771946 965315780 736147550 328184817 1863944157) = (word 412170552 829275044 270757858 2134035542 1124296096 1281480915 390664574 566105077) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10171793569071486478) 412170552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16879883831810388430) 829275044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-532346079683150909) 270757858 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10684464861664320503) 2134035542 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4963892143072872233) 1124296096 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14143748224398162091) 1281480915 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (119228032626583287) 390664574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9937309194978672595) 566105077 2147483647).mpr (by norm_num)
theorem First13Slot2Cell21 : (word 750802159 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 412170552 829275044 270757858 2134035542 1124296096 1281480915 390664574 566105077) = (word 1704560253 1851498990 170049971 1872534403 18379398 1363151737 650664247 1507525078) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9790283584536990567) 1704560253 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14074743021269979522) 1851498990 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1764098629043655062) 170049971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10507926355406310608) 1872534403 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4242784074867196467) 18379398 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10371583870131864143) 1363151737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2120816170798569636) 650664247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9834983567235563248) 1507525078 2147483647).mpr (by norm_num)
theorem First13Slot2Cell20 : (word 1374808720 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1704560253 1851498990 170049971 1872534403 18379398 1363151737 650664247 1507525078) = (word 1582913476 299878614 657868019 624475586 1176984338 195322023 1544968292 961895202) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13672992545953952682) 1582913476 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17642787118536211969) 299878614 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4160944833945170044) 657868019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12734618960520271053) 624475586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7110132409873472873) 1176984338 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16346908819834313399) 195322023 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3773090437945900052) 1544968292 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11118138675366345392) 961895202 2147483647).mpr (by norm_num)
theorem First13Slot2Cell19 : (word 1489873292 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1582913476 299878614 657868019 624475586 1176984338 195322023 1544968292 961895202) = (word 1580037230 844770171 1386009530 1768249723 543020700 313260482 1391221294 2137048093) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1141744177537408991) 1580037230 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18081406676841139282) 844770171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4794429200919059408) 1386009530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9095225234070692647) 1768249723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4201999345177646675) 543020700 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13702093622736633508) 313260482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4455307939976281151) 1391221294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7290215323763518384) 2137048093 2147483647).mpr (by norm_num)
theorem First13Slot2Cell18 : (word 360584890 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1580037230 844770171 1386009530 1768249723 543020700 313260482 1391221294 2137048093) = (word 1040550723 574418270 1322209661 858376519 17190095 1605382213 1312685002 91453120) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8872873797346452816) 1040550723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25336917910842461222) 574418270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (759105783722773533) 1322209661 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12381082453832689531) 858376519 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3199314742077109139) 17190095 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19024374877372538866) 1605382213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1546721215414001226) 1312685002 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12273512057282423389) 91453120 2147483647).mpr (by norm_num)
theorem First13Slot2Cell17 : (word 1253823504 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1040550723 574418270 1322209661 858376519 17190095 1605382213 1312685002 91453120) = (word 430487627 274537521 94168425 895061796 1082169450 91256605 2064500574 375092818) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1355834698127306584) 430487627 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16972662692538422935) 274537521 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (978634727113312054) 94168425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9766030428665920837) 895061796 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2606438875251915704) 1082169450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12825820666329794360) 91256605 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2169095748394249520) 2064500574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8613233484569952736) 375092818 2147483647).mpr (by norm_num)
theorem First13Slot2Cell16 : (word 1778003393 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 430487627 274537521 94168425 895061796 1082169450 91256605 2064500574 375092818) = (word 2143861925 1426156853 1273304077 993972511 1436993411 944952150 1478017275 369590653) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1727243970126802475) 2143861925 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16678548405753296481) 1426156853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3367084347783938381) 1273304077 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7783697998025085168) 993972511 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4089920252536825321) 1436993411 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11393422894661349328) 944952150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3208332538507177495) 1478017275 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5806088905402925898) 369590653 2147483647).mpr (by norm_num)
theorem First13Slot2Cell15 : (word 1202323216 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2143861925 1426156853 1273304077 993972511 1436993411 944952150 1478017275 369590653) = (word 74028171 231160261 1105917624 2112720318 1570004764 1962259296 1386880570 1767122609) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3056758696006779101) 74028171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22458409282209489215) 231160261 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5480171003865727419) 1105917624 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13728280536196333801) 2112720318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5224209217955832294) 1570004764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17889157782896088811) 1962259296 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5200702672794085164) 1386880570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10674509163617137569) 1767122609 2147483647).mpr (by norm_num)
theorem First13Slot2Cell14 : (word 685150272 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 74028171 231160261 1105917624 2112720318 1570004764 1962259296 1386880570 1767122609) = (word 341669978 380056736 1147657344 1390410522 806609738 1803520741 1637453952 248743841) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12033872168394733998) 341669978 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25419716796947972380) 380056736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1701172445913847000) 1147657344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14836300267461655070) 1390410522 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4899737396581327437) 806609738 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17577616673595134058) 1803520741 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (100511109719483356) 1637453952 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14543527502827588915) 248743841 2147483647).mpr (by norm_num)
theorem First13Slot2Cell13 : (word 1597711642 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 341669978 380056736 1147657344 1390410522 806609738 1803520741 1637453952 248743841) = (word 62816509 2132335050 850185891 227129384 2028002616 1768667141 268080459 1842706434) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1214124450791726976) 62816509 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20324421468025464446) 2132335050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (692855240578418252) 850185891 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11720638275771798354) 227129384 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1576021227458432847) 2028002616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14039738011243864407) 1768667141 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1985124149011508608) 268080459 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10517132576968982346) 1842706434 2147483647).mpr (by norm_num)
theorem First13Slot2Cell12 : (word 235093843 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 62816509 2132335050 850185891 227129384 2028002616 1768667141 268080459 1842706434) = (word 35745794 1291679168 215984988 411789051 1904624602 458164903 77865995 54637449) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10203710510791710384) 35745794 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17647026226477386759) 1291679168 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2203184463439577970) 215984988 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13687968366610909582) 411789051 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7181561668762446736) 1904624602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15560623941346797716) 458164903 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (971200673434523727) 77865995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10907217456330523277) 54637449 2147483647).mpr (by norm_num)
theorem First13Slot2Cell11 : (word 342360264 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 35745794 1291679168 215984988 411789051 1904624602 458164903 77865995 54637449) = (word 1868878879 654246790 1664183010 1660482111 628269011 745880375 544215648 854556685) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-884010136032634574) 1868878879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7649980036437156581) 654246790 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2002476681563797253) 1664183010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6998503575629960806) 1660482111 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-163238346720903002) 628269011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6140462806233161327) 745880375 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2009831891391699830) 544215648 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4774648062795158993) 854556685 2147483647).mpr (by norm_num)
theorem First13Slot2Cell10 : (word 2091695403 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1868878879 654246790 1664183010 1660482111 628269011 745880375 544215648 854556685) = (word 895059704 2135970350 1212620600 339675041 1971274788 1114966962 1599948871 2108680209) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3417876018949062852) 895059704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18970721472156613845) 2135970350 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2619679456390884876) 1212620600 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10764483321782650502) 339675041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (335566110184107250) 1971274788 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14129277648341990749) 1114966962 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2258009151532771727) 1599948871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10765597605571443736) 2108680209 2147483647).mpr (by norm_num)
theorem First13Slot2Cell9 : (word 1304998545 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 895059704 2135970350 1212620600 339675041 1971274788 1114966962 1599948871 2108680209) = (word 309430789 619608674 1864562519 1687753203 1084303633 540052881 315249923 1566182893) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5573254153575996346) 309430789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26698713780522890472) 619608674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1378082020258945728) 1864562519 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15934100737103395211) 1687753203 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2586158275893859438) 1084303633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21866769774616497930) 540052881 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4260628143888973712) 315249923 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12468649409519220932) 1566182893 2147483647).mpr (by norm_num)
theorem First13Slot2Cell8 : (word 1514164647 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 309430789 619608674 1864562519 1687753203 1084303633 540052881 315249923 1566182893) = (word 1400337561 2107113589 1249503545 2032759508 882142395 1444681109 1064991939 1772998287) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8627314232420190777) 1400337561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19502069242768750373) 2107113589 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (211173271681199944) 1249503545 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10128057535162041725) 2032759508 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4851457795855475953) 882142395 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12976774313354890907) 1444681109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1510881778977146577) 1064991939 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11271935489266017111) 1772998287 2147483647).mpr (by norm_num)
theorem First13Slot2Cell7 : (word 1750897583 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1400337561 2107113589 1249503545 2032759508 882142395 1444681109 1064991939 1772998287) = (word 309882664 1534778241 947452330 1816230680 1559200432 620086669 2113961900 72824346) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11894705375445948876) 309882664 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26164340236403214808) 1534778241 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1910550095946825716) 947452330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16483525003011096005) 1816230680 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6119921433502274833) 1559200432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21238393968420055029) 620086669 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-461274277613794125) 2113961900 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14826048645217242293) 72824346 2147483647).mpr (by norm_num)
theorem First13Slot2Cell6 : (word 1012475086 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 309882664 1534778241 947452330 1816230680 1559200432 620086669 2113961900 72824346) = (word 188873881 2087850920 1657075903 1622860925 72708255 2140015042 678901250 656395647) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (611304443195582539) 188873881 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24254558786736296504) 2087850920 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3101444890231300443) 1657075903 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13349205395193140562) 1622860925 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2605594492262388697) 72708255 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16708486398680570378) 2140015042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3491575020030661643) 678901250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10820184027085784422) 656395647 2147483647).mpr (by norm_num)
theorem First13Slot2Cell5 : (word 848211777 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 188873881 2087850920 1657075903 1622860925 72708255 2140015042 678901250 656395647) = (word 2100103661 890874598 1260926447 238040630 1589154437 1375818126 623843165 1527679509) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8325754132648225669) 2100103661 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20090290621208301857) 890874598 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4277254317190156744) 1260926447 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13533067192703253601) 238040630 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6250489519394195269) 1589154437 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15844119443257824299) 1375818126 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1399368799097572254) 623843165 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12588463191503675628) 1527679509 2147483647).mpr (by norm_num)
theorem First13Slot2Cell4 : (word 669194655 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2100103661 890874598 1260926447 238040630 1589154437 1375818126 623843165 1527679509) = (word 927169933 1061707643 813577483 1307422700 847994279 712411652 573194849 2035345) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2659083635984864637) 927169933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19058191181559089064) 1061707643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3416638485961476055) 813577483 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12653235116302863185) 1307422700 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (994500929756660480) 847994279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16443932262519365495) 712411652 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4245116453152810120) 573194849 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10406459342500443977) 2035345 2147483647).mpr (by norm_num)
theorem First13Slot2Cell3 : (word 69160112 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 927169933 1061707643 813577483 1307422700 847994279 712411652 573194849 2035345) = (word 202923639 717844553 517157029 1346091961 681691821 1215834241 772167562 1293289358) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1098911231435564454) 202923639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13249627589041531927) 717844553 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1754182093562378753) 517157029 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8813843326862728218) 1346091961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (842099961544986565) 681691821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9976541872875671692) 1215834241 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1356783602773119115) 772167562 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7581092964305936328) 1293289358 2147483647).mpr (by norm_num)
theorem First13Slot2Cell2 : (word 1366163403 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 202923639 717844553 517157029 1346091961 681691821 1215834241 772167562 1293289358) = (word 414774928 1762174882 878059762 1400881336 1180567157 1376535675 1850245433 1509740610) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9800202093385247147) 414774928 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15762118671789199560) 1762174882 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2593957724105126256) 878059762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9789323765531438212) 1400881336 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5136906243948810115) 1180567157 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11994644185117438413) 1376535675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1252301985931418299) 1850245433 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9248723278238363293) 1509740610 2147483647).mpr (by norm_num)
theorem First13Slot2Cell1 : (word 111054653 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 414774928 1762174882 878059762 1400881336 1180567157 1376535675 1850245433 1509740610) = (word 1184062763 1696749715 1239410322 1345041409 1527652954 992783113 976017466 296679078) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7879703687532640592) 1184062763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25868125166308311805) 1696749715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1240710468963684923) 1239410322 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15166501523392248431) 1345041409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3705239143800540903) 1527652954 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20010618299401677920) 992783113 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1061087094186270220) 976017466 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12726849819624161709) 296679078 2147483647).mpr (by norm_num)
theorem First13Slot2Cell0 : (word 716896621 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1184062763 1696749715 1239410322 1345041409 1527652954 992783113 976017466 296679078) = (word 34540999 2126129107 462749248 1640754886 16015513 501318371 793715910 1477544094) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-683307823751872648) 34540999 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20136328797774737178) 2126129107 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3033520505268373656) 462749248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13097855667123917337) 1640754886 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1376545783771262567) 16015513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15476818349116103244) 501318371 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3234460565481515847) 793715910 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10736025090821291196) 1477544094 2147483647).mpr (by norm_num)
def First13Slot2Tail29 : List WideExact := []
theorem First13Slot2Horner29 : horner PinnedGamma First13Slot2Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First13Slot2Tail28 : List WideExact := (word 985339812 91560348 1325728475 560590049 0 0 0 0) :: First13Slot2Tail29
theorem First13Slot2Horner28 : horner PinnedGamma First13Slot2Tail28 = (word 985339812 91560348 1325728475 560590049 0 0 0 0) := by
  rw [First13Slot2Tail28]
  exact horner_step _ _ _ _ _ First13Slot2Horner29 First13Slot2Cell28
def First13Slot2Tail27 : List WideExact := (word 865790568 398939727 1551860808 653327456 0 0 0 0) :: First13Slot2Tail28
theorem First13Slot2Horner27 : horner PinnedGamma First13Slot2Tail27 = (word 1964060835 878850137 1825315053 1703852443 464353475 1022452110 746975025 1987094575) := by
  rw [First13Slot2Tail27]
  exact horner_step _ _ _ _ _ First13Slot2Horner28 First13Slot2Cell27
def First13Slot2Tail26 : List WideExact := (word 792485221 1018849009 708243942 2105223550 0 0 0 0) :: First13Slot2Tail27
theorem First13Slot2Horner26 : horner PinnedGamma First13Slot2Tail26 = (word 2123254496 933935842 312384607 89912887 444194912 1254354847 4423329 2042008128) := by
  rw [First13Slot2Tail26]
  exact horner_step _ _ _ _ _ First13Slot2Horner27 First13Slot2Cell26
def First13Slot2Tail25 : List WideExact := (word 1694830144 0 0 0 0 0 0 0) :: First13Slot2Tail26
theorem First13Slot2Horner25 : horner PinnedGamma First13Slot2Tail25 = (word 1687975471 2147370363 1158049617 1957107195 1993032569 1452728092 413207482 1845875203) := by
  rw [First13Slot2Tail25]
  exact horner_step _ _ _ _ _ First13Slot2Horner26 First13Slot2Cell25
def First13Slot2Tail24 : List WideExact := (word 1116901779 0 0 0 0 0 0 0) :: First13Slot2Tail25
theorem First13Slot2Horner24 : horner PinnedGamma First13Slot2Tail24 = (word 392470734 200415836 1206379134 1514769041 1459100127 615047874 2037954819 1005413189) := by
  rw [First13Slot2Tail24]
  exact horner_step _ _ _ _ _ First13Slot2Horner25 First13Slot2Cell24
def First13Slot2Tail23 : List WideExact := (word 1895248992 0 0 0 0 0 0 0) :: First13Slot2Tail24
theorem First13Slot2Horner23 : horner PinnedGamma First13Slot2Tail23 = (word 1338875158 1067077899 804807771 1147771946 965315780 736147550 328184817 1863944157) := by
  rw [First13Slot2Tail23]
  exact horner_step _ _ _ _ _ First13Slot2Horner24 First13Slot2Cell23
def First13Slot2Tail22 : List WideExact := (word 76332752 0 0 0 0 0 0 0) :: First13Slot2Tail23
theorem First13Slot2Horner22 : horner PinnedGamma First13Slot2Tail22 = (word 412170552 829275044 270757858 2134035542 1124296096 1281480915 390664574 566105077) := by
  rw [First13Slot2Tail22]
  exact horner_step _ _ _ _ _ First13Slot2Horner23 First13Slot2Cell22
def First13Slot2Tail21 : List WideExact := (word 750802159 0 0 0 0 0 0 0) :: First13Slot2Tail22
theorem First13Slot2Horner21 : horner PinnedGamma First13Slot2Tail21 = (word 1704560253 1851498990 170049971 1872534403 18379398 1363151737 650664247 1507525078) := by
  rw [First13Slot2Tail21]
  exact horner_step _ _ _ _ _ First13Slot2Horner22 First13Slot2Cell21
def First13Slot2Tail20 : List WideExact := (word 1374808720 0 0 0 0 0 0 0) :: First13Slot2Tail21
theorem First13Slot2Horner20 : horner PinnedGamma First13Slot2Tail20 = (word 1582913476 299878614 657868019 624475586 1176984338 195322023 1544968292 961895202) := by
  rw [First13Slot2Tail20]
  exact horner_step _ _ _ _ _ First13Slot2Horner21 First13Slot2Cell20
def First13Slot2Tail19 : List WideExact := (word 1489873292 0 0 0 0 0 0 0) :: First13Slot2Tail20
theorem First13Slot2Horner19 : horner PinnedGamma First13Slot2Tail19 = (word 1580037230 844770171 1386009530 1768249723 543020700 313260482 1391221294 2137048093) := by
  rw [First13Slot2Tail19]
  exact horner_step _ _ _ _ _ First13Slot2Horner20 First13Slot2Cell19
def First13Slot2Tail18 : List WideExact := (word 360584890 0 0 0 0 0 0 0) :: First13Slot2Tail19
theorem First13Slot2Horner18 : horner PinnedGamma First13Slot2Tail18 = (word 1040550723 574418270 1322209661 858376519 17190095 1605382213 1312685002 91453120) := by
  rw [First13Slot2Tail18]
  exact horner_step _ _ _ _ _ First13Slot2Horner19 First13Slot2Cell18
def First13Slot2Tail17 : List WideExact := (word 1253823504 0 0 0 0 0 0 0) :: First13Slot2Tail18
theorem First13Slot2Horner17 : horner PinnedGamma First13Slot2Tail17 = (word 430487627 274537521 94168425 895061796 1082169450 91256605 2064500574 375092818) := by
  rw [First13Slot2Tail17]
  exact horner_step _ _ _ _ _ First13Slot2Horner18 First13Slot2Cell17
def First13Slot2Tail16 : List WideExact := (word 1778003393 0 0 0 0 0 0 0) :: First13Slot2Tail17
theorem First13Slot2Horner16 : horner PinnedGamma First13Slot2Tail16 = (word 2143861925 1426156853 1273304077 993972511 1436993411 944952150 1478017275 369590653) := by
  rw [First13Slot2Tail16]
  exact horner_step _ _ _ _ _ First13Slot2Horner17 First13Slot2Cell16
def First13Slot2Tail15 : List WideExact := (word 1202323216 0 0 0 0 0 0 0) :: First13Slot2Tail16
theorem First13Slot2Horner15 : horner PinnedGamma First13Slot2Tail15 = (word 74028171 231160261 1105917624 2112720318 1570004764 1962259296 1386880570 1767122609) := by
  rw [First13Slot2Tail15]
  exact horner_step _ _ _ _ _ First13Slot2Horner16 First13Slot2Cell15
def First13Slot2Tail14 : List WideExact := (word 685150272 0 0 0 0 0 0 0) :: First13Slot2Tail15
theorem First13Slot2Horner14 : horner PinnedGamma First13Slot2Tail14 = (word 341669978 380056736 1147657344 1390410522 806609738 1803520741 1637453952 248743841) := by
  rw [First13Slot2Tail14]
  exact horner_step _ _ _ _ _ First13Slot2Horner15 First13Slot2Cell14
def First13Slot2Tail13 : List WideExact := (word 1597711642 0 0 0 0 0 0 0) :: First13Slot2Tail14
theorem First13Slot2Horner13 : horner PinnedGamma First13Slot2Tail13 = (word 62816509 2132335050 850185891 227129384 2028002616 1768667141 268080459 1842706434) := by
  rw [First13Slot2Tail13]
  exact horner_step _ _ _ _ _ First13Slot2Horner14 First13Slot2Cell13
def First13Slot2Tail12 : List WideExact := (word 235093843 0 0 0 0 0 0 0) :: First13Slot2Tail13
theorem First13Slot2Horner12 : horner PinnedGamma First13Slot2Tail12 = (word 35745794 1291679168 215984988 411789051 1904624602 458164903 77865995 54637449) := by
  rw [First13Slot2Tail12]
  exact horner_step _ _ _ _ _ First13Slot2Horner13 First13Slot2Cell12
def First13Slot2Tail11 : List WideExact := (word 342360264 0 0 0 0 0 0 0) :: First13Slot2Tail12
theorem First13Slot2Horner11 : horner PinnedGamma First13Slot2Tail11 = (word 1868878879 654246790 1664183010 1660482111 628269011 745880375 544215648 854556685) := by
  rw [First13Slot2Tail11]
  exact horner_step _ _ _ _ _ First13Slot2Horner12 First13Slot2Cell11
def First13Slot2Tail10 : List WideExact := (word 2091695403 0 0 0 0 0 0 0) :: First13Slot2Tail11
theorem First13Slot2Horner10 : horner PinnedGamma First13Slot2Tail10 = (word 895059704 2135970350 1212620600 339675041 1971274788 1114966962 1599948871 2108680209) := by
  rw [First13Slot2Tail10]
  exact horner_step _ _ _ _ _ First13Slot2Horner11 First13Slot2Cell10
def First13Slot2Tail9 : List WideExact := (word 1304998545 0 0 0 0 0 0 0) :: First13Slot2Tail10
theorem First13Slot2Horner9 : horner PinnedGamma First13Slot2Tail9 = (word 309430789 619608674 1864562519 1687753203 1084303633 540052881 315249923 1566182893) := by
  rw [First13Slot2Tail9]
  exact horner_step _ _ _ _ _ First13Slot2Horner10 First13Slot2Cell9
def First13Slot2Tail8 : List WideExact := (word 1514164647 0 0 0 0 0 0 0) :: First13Slot2Tail9
theorem First13Slot2Horner8 : horner PinnedGamma First13Slot2Tail8 = (word 1400337561 2107113589 1249503545 2032759508 882142395 1444681109 1064991939 1772998287) := by
  rw [First13Slot2Tail8]
  exact horner_step _ _ _ _ _ First13Slot2Horner9 First13Slot2Cell8
def First13Slot2Tail7 : List WideExact := (word 1750897583 0 0 0 0 0 0 0) :: First13Slot2Tail8
theorem First13Slot2Horner7 : horner PinnedGamma First13Slot2Tail7 = (word 309882664 1534778241 947452330 1816230680 1559200432 620086669 2113961900 72824346) := by
  rw [First13Slot2Tail7]
  exact horner_step _ _ _ _ _ First13Slot2Horner8 First13Slot2Cell7
def First13Slot2Tail6 : List WideExact := (word 1012475086 0 0 0 0 0 0 0) :: First13Slot2Tail7
theorem First13Slot2Horner6 : horner PinnedGamma First13Slot2Tail6 = (word 188873881 2087850920 1657075903 1622860925 72708255 2140015042 678901250 656395647) := by
  rw [First13Slot2Tail6]
  exact horner_step _ _ _ _ _ First13Slot2Horner7 First13Slot2Cell6
def First13Slot2Tail5 : List WideExact := (word 848211777 0 0 0 0 0 0 0) :: First13Slot2Tail6
theorem First13Slot2Horner5 : horner PinnedGamma First13Slot2Tail5 = (word 2100103661 890874598 1260926447 238040630 1589154437 1375818126 623843165 1527679509) := by
  rw [First13Slot2Tail5]
  exact horner_step _ _ _ _ _ First13Slot2Horner6 First13Slot2Cell5
def First13Slot2Tail4 : List WideExact := (word 669194655 0 0 0 0 0 0 0) :: First13Slot2Tail5
theorem First13Slot2Horner4 : horner PinnedGamma First13Slot2Tail4 = (word 927169933 1061707643 813577483 1307422700 847994279 712411652 573194849 2035345) := by
  rw [First13Slot2Tail4]
  exact horner_step _ _ _ _ _ First13Slot2Horner5 First13Slot2Cell4
def First13Slot2Tail3 : List WideExact := (word 69160112 0 0 0 0 0 0 0) :: First13Slot2Tail4
theorem First13Slot2Horner3 : horner PinnedGamma First13Slot2Tail3 = (word 202923639 717844553 517157029 1346091961 681691821 1215834241 772167562 1293289358) := by
  rw [First13Slot2Tail3]
  exact horner_step _ _ _ _ _ First13Slot2Horner4 First13Slot2Cell3
def First13Slot2Tail2 : List WideExact := (word 1366163403 0 0 0 0 0 0 0) :: First13Slot2Tail3
theorem First13Slot2Horner2 : horner PinnedGamma First13Slot2Tail2 = (word 414774928 1762174882 878059762 1400881336 1180567157 1376535675 1850245433 1509740610) := by
  rw [First13Slot2Tail2]
  exact horner_step _ _ _ _ _ First13Slot2Horner3 First13Slot2Cell2
def First13Slot2Tail1 : List WideExact := (word 111054653 0 0 0 0 0 0 0) :: First13Slot2Tail2
theorem First13Slot2Horner1 : horner PinnedGamma First13Slot2Tail1 = (word 1184062763 1696749715 1239410322 1345041409 1527652954 992783113 976017466 296679078) := by
  rw [First13Slot2Tail1]
  exact horner_step _ _ _ _ _ First13Slot2Horner2 First13Slot2Cell1
def First13Slot2Tail0 : List WideExact := (word 716896621 0 0 0 0 0 0 0) :: First13Slot2Tail1
theorem First13Slot2Horner0 : horner PinnedGamma First13Slot2Tail0 = (word 34540999 2126129107 462749248 1640754886 16015513 501318371 793715910 1477544094) := by
  rw [First13Slot2Tail0]
  exact horner_step _ _ _ _ _ First13Slot2Horner1 First13Slot2Cell0
theorem First13Slot2Spine : List.ofFn First13Slot2 = First13Slot2Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First13Slot2Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨216710,by omega⟩ : Fin 262144) 2) = (word 34540999 2126129107 462749248 1640754886 16015513 501318371 793715910 1477544094) := by
  rw [first_batched_horner,First13Word2,First13Slot2Spine,First13Slot2Horner0]
#print axioms First13Slot2Actual
end AspisRefine.PinnedArithmetic
