import AspisPinnedFirst09Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First09Slot2Cell28 : (word 2129578151 2113081146 842258628 1426462818 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 2129578151 2113081146 842258628 1426462818 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First09Slot2Cell27 : (word 2102490049 1288569295 1325962268 1978281339 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2129578151 2113081146 842258628 1426462818 0 0 0 0) = (word 1612735000 928620486 932522780 984297618 577497674 1806221709 642266688 434375330) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1825783027334292972) 1612735000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11043491248262669877) 928620486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1499931925084865237) 932522780 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8104668596182453829) 984297618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-407307108863049317) 577497674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10470534750183039433) 1806221709 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (104879500631670669) 642266688 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6741502743099656339) 434375330 2147483647).mpr (by norm_num)
theorem First09Slot2Cell26 : (word 1493092429 1977070318 1456204889 1951666246 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1612735000 928620486 932522780 984297618 577497674 1806221709 642266688 434375330) = (word 848741842 1238987172 739468344 1217336926 1385271084 517330679 1410663842 397384169) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2753764914454236410) 848741842 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15421860824533076021) 1238987172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (545070335766195982) 739468344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11247651853151745747) 1217336926 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (453889619574422212) 1385271084 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13182013890121563999) 517330679 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (946812497557291964) 1410663842 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9518958717286700253) 397384169 2147483647).mpr (by norm_num)
theorem First09Slot2Cell25 : (word 998147160 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 848741842 1238987172 739468344 1217336926 1385271084 517330679 1410663842 397384169) = (word 1844143563 557596923 2019957639 1803823940 1720442275 647981804 71918131 1233303918) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-278518879743482704) 1844143563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18970857943164007268) 557596923 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3045858893446773370) 2019957639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11049047869516936772) 1803823940 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1997383024355547925) 1720442275 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14036543454252091163) 647981804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3084877428119175896) 71918131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8811411969387126892) 1233303918 2147483647).mpr (by norm_num)
theorem First09Slot2Cell24 : (word 1556098555 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1844143563 557596923 2019957639 1803823940 1720442275 647981804 71918131 1233303918) = (word 2100486540 453800233 811174380 2123407565 1094120909 595376632 229678693 586565405) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4918591358962789602) 2100486540 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20591285361476800324) 453800233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4332302474835307936) 811174380 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12202712368888620109) 2123407565 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-276320840786487684) 1094120909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14679394889394641460) 595376632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3691785708117747535) 229678693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12487638590670259413) 586565405 2147483647).mpr (by norm_num)
theorem First09Slot2Cell23 : (word 50119409 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2100486540 453800233 811174380 2123407565 1094120909 595376632 229678693 586565405) = (word 47080226 1417314519 2013774934 750032575 497059858 1540332809 2061066478 1608969858) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5245745606132521265) 47080226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15331571957832425958) 1417314519 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2915747459178832539) 2013774934 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10188551351498871755) 750032575 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (463531609807843580) 497059858 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11623608201340053729) 1540332809 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (743554584063384326) 2061066478 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9879947268552765213) 1608969858 2147483647).mpr (by norm_num)
theorem First09Slot2Cell22 : (word 1909401904 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 47080226 1417314519 2013774934 750032575 497059858 1540332809 2061066478 1608969858) = (word 1778547974 1557280391 159744757 392258518 429546922 547158218 1692620271 925149656) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4083488763431785518) 1778547974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27866008099374649614) 1557280391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1006228768589401491) 159744757 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14054992846784997573) 392258518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2641426278612544492) 429546922 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20529867702928112887) 547158218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3227154805538489738) 1692620271 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12709410659606126213) 925149656 2147483647).mpr (by norm_num)
theorem First09Slot2Cell21 : (word 1509504019 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1778547974 1557280391 159744757 392258518 429546922 547158218 1692620271 925149656) = (word 1981392528 1727236522 1381076585 1300943613 1286497715 2029323041 1443111566 339199368) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-805924308357999016) 1981392528 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17516400027936098205) 1727236522 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1605723146147607814) 1381076585 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10345987860009724082) 1300943613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1658502500185409338) 1286497715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15806735427961579231) 2029323041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2061442338861659337) 1443111566 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7013811595806221454) 339199368 2147483647).mpr (by norm_num)
theorem First09Slot2Cell20 : (word 125692700 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1981392528 1727236522 1381076585 1300943613 1286497715 2029323041 1443111566 339199368) = (word 196297161 2070877085 1243105194 759709946 490044720 603816037 1109891830 421098874) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-88274153359639671) 196297161 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24427480384793437087) 2070877085 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2837715062386661897) 1243105194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16490734014363241097) 759709946 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2912936045078893923) 490044720 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19914781229890566233) 603816037 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3428785892863286721) 1109891830 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13187455499770196903) 421098874 2147483647).mpr (by norm_num)
theorem First09Slot2Cell19 : (word 90126436 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 196297161 2070877085 1243105194 759709946 490044720 603816037 1109891830 421098874) = (word 421541170 1377275085 610895361 769603067 639271636 721982607 559155027 1350334506) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1048569307531133528) 421541170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17354932471629960838) 1377275085 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8075128459827564) 610895361 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9931255681446929696) 769603067 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1487437230147148956) 639271636 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13446951992988417373) 721982607 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1997142279540013742) 559155027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8071311526901209605) 1350334506 2147483647).mpr (by norm_num)
theorem First09Slot2Cell18 : (word 2068830963 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 421541170 1377275085 610895361 769603067 639271636 721982607 559155027 1350334506) = (word 820313981 1590430510 454344630 27760640 2013577489 1900710183 1910709421 730665290) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7917278617289841304) 820313981 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14297003725887748324) 1590430510 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1837994524600140729) 454344630 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8986034424843729560) 27760640 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5018586486940896073) 2013577489 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11935697778166091101) 1900710183 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-259602860166630520) 1910709421 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7840644404324724786) 730665290 2147483647).mpr (by norm_num)
theorem First09Slot2Cell17 : (word 620617510 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 820313981 1590430510 454344630 27760640 2013577489 1900710183 1910709421 730665290) = (word 1577410897 665593136 647630699 2021979804 1849289335 2077949128 1895400393 1800950294) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (754774569307497056) 1577410897 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21484074367641886093) 665593136 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2397244231393516944) 647630699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14680110120987296217) 2021979804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2750698243932358530) 1849289335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18018203476974105491) 2077949128 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4348402860900761871) 1895400393 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9904202398605425374) 1800950294 2147483647).mpr (by norm_num)
theorem First09Slot2Cell16 : (word 1040564462 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1577410897 665593136 647630699 2021979804 1849289335 2077949128 1895400393 1800950294) = (word 1633516383 1249726078 801689593 1443147750 1155814414 1137469919 149291400 618957725) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9889747446519800527) 1633516383 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28795493773731759213) 1249726078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (662826426938107322) 801689593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17939921063829168530) 1443147750 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1438373363657435657) 1155814414 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22217385399432799549) 1137469919 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1230931892828353910) 149291400 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15565380935613275294) 618957725 2147483647).mpr (by norm_num)
theorem First09Slot2Cell15 : (word 416491258 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1633516383 1249726078 801689593 1443147750 1155814414 1137469919 149291400 618957725) = (word 1093793413 1640853260 1655491399 746293716 1837192176 2001466142 647104246 1768881636) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5432193517605092103) 1093793413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14702748704234282737) 1640853260 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1140598598166403716) 1655491399 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11228371471767513368) 746293716 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1318358443339754501) 1837192176 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12423492884034599219) 2001466142 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (552906026760365250) 647104246 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9762701655940715270) 1768881636 2147483647).mpr (by norm_num)
theorem First09Slot2Cell14 : (word 797465888 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1093793413 1640853260 1655491399 746293716 1837192176 2001466142 647104246 1768881636) = (word 719299506 1198452791 869754563 2034083362 1109260979 618087499 1469661394 924128838) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7480136085998324741) 719299506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23570257826035674873) 1198452791 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (352102740334317468) 869754563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15956102214219381062) 2034083362 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3645054819795097908) 1109260979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19297344928664478294) 618087499 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2848070385525358328) 1469661394 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13764407474160080620) 924128838 2147483647).mpr (by norm_num)
theorem First09Slot2Cell13 : (word 45738517 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 719299506 1198452791 869754563 2034083362 1109260979 618087499 1469661394 924128838) = (word 1901778171 1770535146 2040914473 1372332694 1954626015 455145664 675697424 546381801) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5963038499239312171) 1901778171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22482239325664071116) 1770535146 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (826300930008197511) 2040914473 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12509044053466810367) 1372332694 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1560006538124477123) 1954626015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16142448394564401705) 455145664 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1085682105983440593) 675697424 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11292568790092650735) 546381801 2147483647).mpr (by norm_num)
theorem First09Slot2Cell12 : (word 1584373348 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1901778171 1770535146 2040914473 1372332694 1954626015 455145664 675697424 546381801) = (word 1185529364 1380559573 593601228 6892969 200465861 620598749 651540486 910408307) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1301360275777848711) 1185529364 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22932648439407142479) 1380559573 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6230139743199679646) 593601228 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13927132941367571048) 6892969 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2973660985336380402) 200465861 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17256764774256272790) 620598749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5888069858413279063) 651540486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12015226084535986563) 910408307 2147483647).mpr (by norm_num)
theorem First09Slot2Cell11 : (word 856763986 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1185529364 1380559573 593601228 6892969 200465861 620598749 651540486 910408307) = (word 1045710266 830330645 1645620137 1591994917 509531189 211368366 1848488599 505726065) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2030013073532886528) 1045710266 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11635227996273283748) 830330645 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (112740337607580207) 1645620137 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7434460341646058895) 1591994917 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1005959072210839270) 509531189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11097887691223727503) 211368366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1330236043785522515) 1848488599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5501075549683271246) 505726065 2147483647).mpr (by norm_num)
theorem First09Slot2Cell10 : (word 1903166436 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1045710266 830330645 1645620137 1591994917 509531189 211368366 1848488599 505726065) = (word 1387301132 1800872649 1520882467 1749233303 852035357 1546956237 1237118854 1511243753) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1355506728939099308) 1387301132 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23404638154000117241) 1800872649 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3620032733812421108) 1520882467 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10684894179767775563) 1749233303 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3056688439709791035) 852035357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15962498702080757196) 1546956237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4041173939065629427) 1237118854 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10007495298732013568) 1511243753 2147483647).mpr (by norm_num)
theorem First09Slot2Cell9 : (word 1593031483 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1387301132 1800872649 1520882467 1749233303 852035357 1546956237 1237118854 1511243753) = (word 943033921 1417983005 738918725 1629388533 1816529952 1846752188 2014222786 1339084287) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8431266160070537711) 943033921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26279580765052013863) 1417983005 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-654017803959790406) 738918725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15989815666963121583) 1629388533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3746660327786042479) 1816529952 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20839303401075051432) 1846752188 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (985690902883391604) 2014222786 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14365094578042350379) 1339084287 2147483647).mpr (by norm_num)
theorem First09Slot2Cell8 : (word 218812445 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 943033921 1417983005 738918725 1629388533 1816529952 1846752188 2014222786 1339084287) = (word 684338663 2049079071 932138592 2021741368 1312572040 1196933405 1125406466 586578700) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6801246699113156202) 684338663 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27831859169246656049) 2049079071 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (565702008072028267) 932138592 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17332180321121126109) 2021741368 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1144343347117207819) 1312572040 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21493774607641300184) 1196933405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1946648701125300646) 1125406466 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14221861435976848329) 586578700 2147483647).mpr (by norm_num)
theorem First09Slot2Cell7 : (word 1440433620 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 684338663 2049079071 932138592 2021741368 1312572040 1196933405 1125406466 586578700) = (word 1748231464 219650712 1335882829 1101395225 1865261001 768567313 1987650994 683289998) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6419419464900502234) 1748231464 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22093777695787573008) 219650712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-194987049193215058) 1335882829 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14509613447641887738) 1101395225 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2736310323121207482) 1865261001 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16903129521889702545) 768567313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (443053117046329542) 1987650994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12343223629073501327) 683289998 2147483647).mpr (by norm_num)
theorem First09Slot2Cell6 : (word 1380565232 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1748231464 219650712 1335882829 1101395225 1865261001 768567313 1987650994 683289998) = (word 677916693 1899883901 1024209318 997307724 740169058 1724951128 1255708428 1069469790) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3715067845798464265) 677916693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24875284493717497489) 1899883901 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7084312640661168133) 1024209318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13045671925527519819) 997307724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7045040266894643145) 740169058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17642417357637009435) 1724951128 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6713826945341061881) 1255708428 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10905871730275512127) 1069469790 2147483647).mpr (by norm_num)
theorem First09Slot2Cell5 : (word 1253799924 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 677916693 1899883901 1024209318 997307724 740169058 1724951128 1255708428 1069469790) = (word 1654083365 1511614563 215688363 592645728 1391493886 1915381751 1086104666 856692059) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6136490745065262389) 1654083365 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21277502296518273321) 1511614563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1715549093948237237) 215688363 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13812912319743682873) 592645728 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3362484044305242664) 1391493886 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17534169381561344934) 1915381751 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (636971963210706714) 1086104666 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11396784773780016796) 856692059 2147483647).mpr (by norm_num)
theorem First09Slot2Cell4 : (word 1432362874 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1654083365 1511614563 215688363 592645728 1391493886 1915381751 1086104666 856692059) = (word 1913263427 2131996287 2040769888 861558244 1098619394 1380843639 929343227 44978832) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3947437337728102411) 1913263427 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17656702780041151290) 2131996287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (684374543231674198) 2040769888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13729460280856454941) 861558244 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (160191642530832156) 1098619394 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16264359315553437492) 1380843639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1341445954748357377) 929343227 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9929399696505549241) 44978832 2147483647).mpr (by norm_num)
theorem First09Slot2Cell3 : (word 2099142543 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1913263427 2131996287 2040769888 861558244 1098619394 1380843639 929343227 44978832) = (word 2121148723 776383171 1496508215 998853988 1914550939 1435475833 598161316 852724226) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3638694444614528656) 2121148723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21809961524502827479) 776383171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4232394896242765247) 1496508215 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14293751367755241243) 998853988 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3627199282273119628) 1914550939 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17735846609822603882) 1435475833 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5061999690395388887) 598161316 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11498261042613418753) 852724226 2147483647).mpr (by norm_num)
theorem First09Slot2Cell2 : (word 654391454 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2121148723 776383171 1496508215 998853988 1914550939 1435475833 598161316 852724226) = (word 2003664677 579783363 315872680 632398062 1740490557 767477534 1395499707 1655096945) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-955701908210439477) 2003664677 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20279109387575037352) 579783363 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4876895097334491430) 315872680 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13644073599223375775) 632398062 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2890731494916089160) 1740490557 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16071228502030800066) 767477534 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4631257391212696220) 1395499707 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11700204444165067400) 1655096945 2147483647).mpr (by norm_num)
theorem First09Slot2Cell1 : (word 157569973 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2003664677 579783363 315872680 632398062 1740490557 767477534 1395499707 1655096945) = (word 1385698430 1258343800 1544696207 832050584 1504393747 242630250 1909056770 409174824) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3681942094583571929) 1385698430 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20147849657978566764) 1258343800 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3729886628438327630) 1544696207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12164746175273262386) 832050584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1799296158275368302) 1504393747 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16778845612543139847) 242630250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3522567292653440110) 1909056770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9449134774722453279) 409174824 2147483647).mpr (by norm_num)
theorem First09Slot2Cell0 : (word 1684312074 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1385698430 1258343800 1544696207 832050584 1504393747 242630250 1909056770 409174824) = (word 324357881 500683938 1851273488 1850432237 578007491 2102349688 2093149942 1659853188) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5461018560656732179) 324357881 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23862617666379693040) 500683938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6509317669448889650) 1851273488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12178468540961399217) 1850432237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6049216477159845142) 578007491 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17316992277468065281) 2102349688 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6845049920123432368) 2093149942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9636731972348166187) 1659853188 2147483647).mpr (by norm_num)
def First09Slot2Tail29 : List WideExact := []
theorem First09Slot2Horner29 : horner PinnedGamma First09Slot2Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First09Slot2Tail28 : List WideExact := (word 2129578151 2113081146 842258628 1426462818 0 0 0 0) :: First09Slot2Tail29
theorem First09Slot2Horner28 : horner PinnedGamma First09Slot2Tail28 = (word 2129578151 2113081146 842258628 1426462818 0 0 0 0) := by
  rw [First09Slot2Tail28]
  exact horner_step _ _ _ _ _ First09Slot2Horner29 First09Slot2Cell28
def First09Slot2Tail27 : List WideExact := (word 2102490049 1288569295 1325962268 1978281339 0 0 0 0) :: First09Slot2Tail28
theorem First09Slot2Horner27 : horner PinnedGamma First09Slot2Tail27 = (word 1612735000 928620486 932522780 984297618 577497674 1806221709 642266688 434375330) := by
  rw [First09Slot2Tail27]
  exact horner_step _ _ _ _ _ First09Slot2Horner28 First09Slot2Cell27
def First09Slot2Tail26 : List WideExact := (word 1493092429 1977070318 1456204889 1951666246 0 0 0 0) :: First09Slot2Tail27
theorem First09Slot2Horner26 : horner PinnedGamma First09Slot2Tail26 = (word 848741842 1238987172 739468344 1217336926 1385271084 517330679 1410663842 397384169) := by
  rw [First09Slot2Tail26]
  exact horner_step _ _ _ _ _ First09Slot2Horner27 First09Slot2Cell26
def First09Slot2Tail25 : List WideExact := (word 998147160 0 0 0 0 0 0 0) :: First09Slot2Tail26
theorem First09Slot2Horner25 : horner PinnedGamma First09Slot2Tail25 = (word 1844143563 557596923 2019957639 1803823940 1720442275 647981804 71918131 1233303918) := by
  rw [First09Slot2Tail25]
  exact horner_step _ _ _ _ _ First09Slot2Horner26 First09Slot2Cell25
def First09Slot2Tail24 : List WideExact := (word 1556098555 0 0 0 0 0 0 0) :: First09Slot2Tail25
theorem First09Slot2Horner24 : horner PinnedGamma First09Slot2Tail24 = (word 2100486540 453800233 811174380 2123407565 1094120909 595376632 229678693 586565405) := by
  rw [First09Slot2Tail24]
  exact horner_step _ _ _ _ _ First09Slot2Horner25 First09Slot2Cell24
def First09Slot2Tail23 : List WideExact := (word 50119409 0 0 0 0 0 0 0) :: First09Slot2Tail24
theorem First09Slot2Horner23 : horner PinnedGamma First09Slot2Tail23 = (word 47080226 1417314519 2013774934 750032575 497059858 1540332809 2061066478 1608969858) := by
  rw [First09Slot2Tail23]
  exact horner_step _ _ _ _ _ First09Slot2Horner24 First09Slot2Cell23
def First09Slot2Tail22 : List WideExact := (word 1909401904 0 0 0 0 0 0 0) :: First09Slot2Tail23
theorem First09Slot2Horner22 : horner PinnedGamma First09Slot2Tail22 = (word 1778547974 1557280391 159744757 392258518 429546922 547158218 1692620271 925149656) := by
  rw [First09Slot2Tail22]
  exact horner_step _ _ _ _ _ First09Slot2Horner23 First09Slot2Cell22
def First09Slot2Tail21 : List WideExact := (word 1509504019 0 0 0 0 0 0 0) :: First09Slot2Tail22
theorem First09Slot2Horner21 : horner PinnedGamma First09Slot2Tail21 = (word 1981392528 1727236522 1381076585 1300943613 1286497715 2029323041 1443111566 339199368) := by
  rw [First09Slot2Tail21]
  exact horner_step _ _ _ _ _ First09Slot2Horner22 First09Slot2Cell21
def First09Slot2Tail20 : List WideExact := (word 125692700 0 0 0 0 0 0 0) :: First09Slot2Tail21
theorem First09Slot2Horner20 : horner PinnedGamma First09Slot2Tail20 = (word 196297161 2070877085 1243105194 759709946 490044720 603816037 1109891830 421098874) := by
  rw [First09Slot2Tail20]
  exact horner_step _ _ _ _ _ First09Slot2Horner21 First09Slot2Cell20
def First09Slot2Tail19 : List WideExact := (word 90126436 0 0 0 0 0 0 0) :: First09Slot2Tail20
theorem First09Slot2Horner19 : horner PinnedGamma First09Slot2Tail19 = (word 421541170 1377275085 610895361 769603067 639271636 721982607 559155027 1350334506) := by
  rw [First09Slot2Tail19]
  exact horner_step _ _ _ _ _ First09Slot2Horner20 First09Slot2Cell19
def First09Slot2Tail18 : List WideExact := (word 2068830963 0 0 0 0 0 0 0) :: First09Slot2Tail19
theorem First09Slot2Horner18 : horner PinnedGamma First09Slot2Tail18 = (word 820313981 1590430510 454344630 27760640 2013577489 1900710183 1910709421 730665290) := by
  rw [First09Slot2Tail18]
  exact horner_step _ _ _ _ _ First09Slot2Horner19 First09Slot2Cell18
def First09Slot2Tail17 : List WideExact := (word 620617510 0 0 0 0 0 0 0) :: First09Slot2Tail18
theorem First09Slot2Horner17 : horner PinnedGamma First09Slot2Tail17 = (word 1577410897 665593136 647630699 2021979804 1849289335 2077949128 1895400393 1800950294) := by
  rw [First09Slot2Tail17]
  exact horner_step _ _ _ _ _ First09Slot2Horner18 First09Slot2Cell17
def First09Slot2Tail16 : List WideExact := (word 1040564462 0 0 0 0 0 0 0) :: First09Slot2Tail17
theorem First09Slot2Horner16 : horner PinnedGamma First09Slot2Tail16 = (word 1633516383 1249726078 801689593 1443147750 1155814414 1137469919 149291400 618957725) := by
  rw [First09Slot2Tail16]
  exact horner_step _ _ _ _ _ First09Slot2Horner17 First09Slot2Cell16
def First09Slot2Tail15 : List WideExact := (word 416491258 0 0 0 0 0 0 0) :: First09Slot2Tail16
theorem First09Slot2Horner15 : horner PinnedGamma First09Slot2Tail15 = (word 1093793413 1640853260 1655491399 746293716 1837192176 2001466142 647104246 1768881636) := by
  rw [First09Slot2Tail15]
  exact horner_step _ _ _ _ _ First09Slot2Horner16 First09Slot2Cell15
def First09Slot2Tail14 : List WideExact := (word 797465888 0 0 0 0 0 0 0) :: First09Slot2Tail15
theorem First09Slot2Horner14 : horner PinnedGamma First09Slot2Tail14 = (word 719299506 1198452791 869754563 2034083362 1109260979 618087499 1469661394 924128838) := by
  rw [First09Slot2Tail14]
  exact horner_step _ _ _ _ _ First09Slot2Horner15 First09Slot2Cell14
def First09Slot2Tail13 : List WideExact := (word 45738517 0 0 0 0 0 0 0) :: First09Slot2Tail14
theorem First09Slot2Horner13 : horner PinnedGamma First09Slot2Tail13 = (word 1901778171 1770535146 2040914473 1372332694 1954626015 455145664 675697424 546381801) := by
  rw [First09Slot2Tail13]
  exact horner_step _ _ _ _ _ First09Slot2Horner14 First09Slot2Cell13
def First09Slot2Tail12 : List WideExact := (word 1584373348 0 0 0 0 0 0 0) :: First09Slot2Tail13
theorem First09Slot2Horner12 : horner PinnedGamma First09Slot2Tail12 = (word 1185529364 1380559573 593601228 6892969 200465861 620598749 651540486 910408307) := by
  rw [First09Slot2Tail12]
  exact horner_step _ _ _ _ _ First09Slot2Horner13 First09Slot2Cell12
def First09Slot2Tail11 : List WideExact := (word 856763986 0 0 0 0 0 0 0) :: First09Slot2Tail12
theorem First09Slot2Horner11 : horner PinnedGamma First09Slot2Tail11 = (word 1045710266 830330645 1645620137 1591994917 509531189 211368366 1848488599 505726065) := by
  rw [First09Slot2Tail11]
  exact horner_step _ _ _ _ _ First09Slot2Horner12 First09Slot2Cell11
def First09Slot2Tail10 : List WideExact := (word 1903166436 0 0 0 0 0 0 0) :: First09Slot2Tail11
theorem First09Slot2Horner10 : horner PinnedGamma First09Slot2Tail10 = (word 1387301132 1800872649 1520882467 1749233303 852035357 1546956237 1237118854 1511243753) := by
  rw [First09Slot2Tail10]
  exact horner_step _ _ _ _ _ First09Slot2Horner11 First09Slot2Cell10
def First09Slot2Tail9 : List WideExact := (word 1593031483 0 0 0 0 0 0 0) :: First09Slot2Tail10
theorem First09Slot2Horner9 : horner PinnedGamma First09Slot2Tail9 = (word 943033921 1417983005 738918725 1629388533 1816529952 1846752188 2014222786 1339084287) := by
  rw [First09Slot2Tail9]
  exact horner_step _ _ _ _ _ First09Slot2Horner10 First09Slot2Cell9
def First09Slot2Tail8 : List WideExact := (word 218812445 0 0 0 0 0 0 0) :: First09Slot2Tail9
theorem First09Slot2Horner8 : horner PinnedGamma First09Slot2Tail8 = (word 684338663 2049079071 932138592 2021741368 1312572040 1196933405 1125406466 586578700) := by
  rw [First09Slot2Tail8]
  exact horner_step _ _ _ _ _ First09Slot2Horner9 First09Slot2Cell8
def First09Slot2Tail7 : List WideExact := (word 1440433620 0 0 0 0 0 0 0) :: First09Slot2Tail8
theorem First09Slot2Horner7 : horner PinnedGamma First09Slot2Tail7 = (word 1748231464 219650712 1335882829 1101395225 1865261001 768567313 1987650994 683289998) := by
  rw [First09Slot2Tail7]
  exact horner_step _ _ _ _ _ First09Slot2Horner8 First09Slot2Cell7
def First09Slot2Tail6 : List WideExact := (word 1380565232 0 0 0 0 0 0 0) :: First09Slot2Tail7
theorem First09Slot2Horner6 : horner PinnedGamma First09Slot2Tail6 = (word 677916693 1899883901 1024209318 997307724 740169058 1724951128 1255708428 1069469790) := by
  rw [First09Slot2Tail6]
  exact horner_step _ _ _ _ _ First09Slot2Horner7 First09Slot2Cell6
def First09Slot2Tail5 : List WideExact := (word 1253799924 0 0 0 0 0 0 0) :: First09Slot2Tail6
theorem First09Slot2Horner5 : horner PinnedGamma First09Slot2Tail5 = (word 1654083365 1511614563 215688363 592645728 1391493886 1915381751 1086104666 856692059) := by
  rw [First09Slot2Tail5]
  exact horner_step _ _ _ _ _ First09Slot2Horner6 First09Slot2Cell5
def First09Slot2Tail4 : List WideExact := (word 1432362874 0 0 0 0 0 0 0) :: First09Slot2Tail5
theorem First09Slot2Horner4 : horner PinnedGamma First09Slot2Tail4 = (word 1913263427 2131996287 2040769888 861558244 1098619394 1380843639 929343227 44978832) := by
  rw [First09Slot2Tail4]
  exact horner_step _ _ _ _ _ First09Slot2Horner5 First09Slot2Cell4
def First09Slot2Tail3 : List WideExact := (word 2099142543 0 0 0 0 0 0 0) :: First09Slot2Tail4
theorem First09Slot2Horner3 : horner PinnedGamma First09Slot2Tail3 = (word 2121148723 776383171 1496508215 998853988 1914550939 1435475833 598161316 852724226) := by
  rw [First09Slot2Tail3]
  exact horner_step _ _ _ _ _ First09Slot2Horner4 First09Slot2Cell3
def First09Slot2Tail2 : List WideExact := (word 654391454 0 0 0 0 0 0 0) :: First09Slot2Tail3
theorem First09Slot2Horner2 : horner PinnedGamma First09Slot2Tail2 = (word 2003664677 579783363 315872680 632398062 1740490557 767477534 1395499707 1655096945) := by
  rw [First09Slot2Tail2]
  exact horner_step _ _ _ _ _ First09Slot2Horner3 First09Slot2Cell2
def First09Slot2Tail1 : List WideExact := (word 157569973 0 0 0 0 0 0 0) :: First09Slot2Tail2
theorem First09Slot2Horner1 : horner PinnedGamma First09Slot2Tail1 = (word 1385698430 1258343800 1544696207 832050584 1504393747 242630250 1909056770 409174824) := by
  rw [First09Slot2Tail1]
  exact horner_step _ _ _ _ _ First09Slot2Horner2 First09Slot2Cell1
def First09Slot2Tail0 : List WideExact := (word 1684312074 0 0 0 0 0 0 0) :: First09Slot2Tail1
theorem First09Slot2Horner0 : horner PinnedGamma First09Slot2Tail0 = (word 324357881 500683938 1851273488 1850432237 578007491 2102349688 2093149942 1659853188) := by
  rw [First09Slot2Tail0]
  exact horner_step _ _ _ _ _ First09Slot2Horner1 First09Slot2Cell0
theorem First09Slot2Spine : List.ofFn First09Slot2 = First09Slot2Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First09Slot2Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨252643,by omega⟩ : Fin 262144) 2) = (word 324357881 500683938 1851273488 1850432237 578007491 2102349688 2093149942 1659853188) := by
  rw [first_batched_horner,First09Word2,First09Slot2Spine,First09Slot2Horner0]
#print axioms First09Slot2Actual
end AspisRefine.PinnedArithmetic
