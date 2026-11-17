import AspisPinnedSecondFoldCertificates
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisCircleGroupOrder
theorem CirclePower0 : (g^(0:Nat)).val = (1,0) := by rfl
theorem CirclePower1 : (g^(1:Nat)).val = (2,1268011823) := by rw [pow_one]; rfl
theorem CirclePower2 : (g^(2:Nat)).val = (7,777079998) := by
  exact circle_power_even 1 2 1268011823 7 777079998 CirclePower1 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1607853983267783325) 7 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5072047292) 777079998 2147483647).mpr (by norm_num))
theorem CirclePower4 : (g^(4:Nat)).val = (97,141701737) := by
  exact circle_power_even 2 7 777079998 97 141701737 CirclePower2 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-603853323291679955) 97 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (10879119972) 141701737 2147483647).mpr (by norm_num))
theorem CirclePower5 : (g^(5:Nat)).val = (362,873982426) := by
  exact circle_power_odd 4 97 141701737 362 873982426 CirclePower4 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-179679477855636357) 362 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (123280550305) 873982426 2147483647).mpr (by norm_num))
theorem CirclePower10 : (g^(10:Nat)).val = (262087,1403084206) := by
  exact circle_power_even 5 362 873982426 262087 1403084206 CirclePower5 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-763845280956714432) 262087 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (632763276424) 1403084206 2147483647).mpr (by norm_num))
theorem CirclePower11 : (g^(11:Nat)).val = (978122,536515175) := by
  exact circle_power_odd 10 262087 1403084206 978122 536515175 CirclePower10 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1779127361872043364) 978122 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (332332220823013) 536515175 2147483647).mpr (by norm_num))
theorem CirclePower22 : (g^(22:Nat)).val = (37364290,2024302508) := by
  exact circle_power_even 11 978122 536515175 37364290 2024302508 CirclePower11 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-287847576282633741) 37364290 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1049554592002700) 2024302508 2147483647).mpr (by norm_num))
theorem CirclePower44 : (g^(44:Nat)).val = (621742329,545390881) := by
  exact circle_power_even 22 37364290 2024302508 621742329 545390881 CirclePower22 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-4096404553727885964) 621742329 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (151273251913278640) 545390881 2147483647).mpr (by norm_num))
theorem CirclePower45 : (g^(45:Nat)).val = (1184649672,663036851) := by
  exact circle_power_odd 44 621742329 545390881 1184649672 663036851 CirclePower44 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-691562084020901405) 1184649672 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (788376625122337529) 663036851 2147483647).mpr (by norm_num))
theorem CirclePower90 : (g^(90:Nat)).val = (430426420,308360131) := by
  exact circle_power_even 45 1184649672 663036851 430426420 308360131 CirclePower45 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (963776979585711383) 430426420 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1570932776122125744) 308360131 2147483647).mpr (by norm_num))
theorem CirclePower180 : (g^(180:Nat)).val = (440283696,1083008219) := by
  exact circle_power_even 90 430426420 308360131 440283696 1083008219 CirclePower90 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (90180932643679239) 440283696 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (265452694514122040) 1083008219 2147483647).mpr (by norm_num))
theorem CirclePower360 : (g^(360:Nat)).val = (1022383927,1626835633) := by
  exact circle_power_even 180 440283696 1083008219 1022383927 1626835633 CirclePower180 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-979057069458131545) 1022383927 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (953661722919394848) 1626835633 2147483647).mpr (by norm_num))
theorem CirclePower361 : (g^(361:Nat)).val = (669084783,186474006) := by
  exact circle_power_odd 360 1022383927 1626835633 669084783 186474006 CirclePower360 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2062846814676921105) 669084783 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1296394910334840187) 186474006 2147483647).mpr (by norm_num))
theorem CirclePower722 : (g^(722:Nat)).val = (1324451431,141767293) := by
  exact circle_power_even 361 669084783 186474006 1324451431 141767293 CirclePower361 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (412901891928469053) 1324451431 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (249533839679301396) 141767293 2147483647).mpr (by norm_num))
theorem CirclePower723 : (g^(723:Nat)).val = (1662842518,1828353588) := by
  exact circle_power_odd 722 1324451431 141767293 1662842518 1828353588 CirclePower722 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-179762600989802277) 1662842518 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1679420073780803299) 1828353588 2147483647).mpr (by norm_num))
theorem CirclePower1446 : (g^(1446:Nat)).val = (1579608003,1288910143) := by
  exact circle_power_even 723 1662842518 1828353588 1579608003 1288910143 CirclePower723 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-577831603083893420) 1579608003 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6080528168128509168) 1288910143 2147483647).mpr (by norm_num))
theorem CirclePower2892 : (g^(2892:Nat)).val = (837639557,932428235) := by
  exact circle_power_even 1446 1579608003 1288910143 837639557 932428235 CirclePower1446 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (833872086413367560) 837639557 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4071945554061348858) 932428235 2147483647).mpr (by norm_num))
theorem CirclePower2893 : (g^(2893:Nat)).val = (1196546043,879537588) := by
  exact circle_power_odd 2892 837639557 932428235 1196546043 879537588 CirclePower2892 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1182330024403743291) 1196546043 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1062136863553338881) 879537588 2147483647).mpr (by norm_num))
theorem CirclePower5786 : (g^(5786:Nat)).val = (160768016,1463063074) := by
  exact circle_power_even 2893 1196546043 879537588 160768016 1463063074 CirclePower2893 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (658136064314100105) 160768016 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2104814441182328568) 1463063074 2147483647).mpr (by norm_num))
theorem CirclePower11572 : (g^(11572:Nat)).val = (1857506940,398285537) := by
  exact circle_power_even 5786 160768016 1463063074 1857506940 398285537 CirclePower5786 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2114707203533753220) 1857506940 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (470427495379682368) 398285537 2147483647).mpr (by norm_num))
theorem CirclePower11573 : (g^(11573:Nat)).val = (438011148,1722025577) := by
  exact circle_power_odd 11572 1857506940 398285537 438011148 1722025577 CirclePower11572 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-505030766130890071) 438011148 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2355340762021122694) 1722025577 2147483647).mpr (by norm_num))
theorem CirclePower23146 : (g^(23146:Nat)).val = (369187086,1712224517) := by
  exact circle_power_even 11573 438011148 1722025577 369187086 1712224517 CirclePower11573 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2773518322069905025) 369187086 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1508532799734264792) 1712224517 2147483647).mpr (by norm_num))
theorem CirclePower46292 : (g^(46292:Nat)).val = (2042521287,719050338) := by
  exact circle_power_even 23146 369187086 1712224517 2042521287 719050338 CirclePower23146 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2795413692146711893) 2042521287 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1264262360017974924) 719050338 2147483647).mpr (by norm_num))
theorem CirclePower92584 : (g^(92584:Nat)).val = (350521462,2140964645) := by
  exact circle_power_even 46292 2042521287 719050338 350521462 2140964645 CirclePower46292 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3654859819270222125) 350521462 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2937351243579090012) 2140964645 2147483647).mpr (by norm_num))
theorem CirclePower185168 : (g^(185168:Nat)).val = (481112606,527728145) := by
  exact circle_power_even 92584 350521462 2140964645 481112606 527728145 CirclePower92584 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-4460864315817358581) 481112606 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1500908114911421980) 527728145 2147483647).mpr (by norm_num))
theorem CirclePower185169 : (g^(185169:Nat)).val = (1051789084,2117836774) := by
  exact circle_power_odd 185168 481112606 527728145 1051789084 2117836774 CirclePower185168 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-669165526227633123) 1051789084 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (610056473657797028) 2117836774 2147483647).mpr (by norm_num))
theorem CirclePower370338 : (g^(370338:Nat)).val = (121503121,1601993763) := by
  exact circle_power_even 185169 1051789084 2117836774 121503121 1601993763 CirclePower185169 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3378972324085168020) 121503121 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4455035201173950032) 1601993763 2147483647).mpr (by norm_num))
theorem CirclePower740676 : (g^(740676:Nat)).val = (22389700,1440606256) := by
  exact circle_power_even 370338 121503121 1601993763 22389700 1440606256 CirclePower370338 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2551621008278159528) 22389700 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (389294484054068646) 1440606256 2147483647).mpr (by norm_num))
theorem CirclePower1481352 : (g^(1481352:Nat)).val = (1641905109,589498257) := by
  exact circle_power_even 740676 22389700 1440606256 1641905109 589498257 CirclePower740676 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2074845086160247536) 1641905109 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (64509483779926400) 589498257 2147483647).mpr (by norm_num))
theorem CirclePower2962704 : (g^(2962704:Nat)).val = (2096569419,1235525044) := by
  exact circle_power_even 1481352 1641905109 589498257 2096569419 1235525044 CirclePower1481352 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2348344191954263832) 2096569419 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1935800399829790026) 1235525044 2147483647).mpr (by norm_num))
theorem CirclePower5925408 : (g^(5925408:Nat)).val = (2075542451,1779896548) := by
  exact circle_power_even 2962704 2096569419 1235525044 2075542451 1779896548 CirclePower2962704 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2869081194334795625) 2075542451 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5180728047318058872) 1779896548 2147483647).mpr (by norm_num))
theorem CirclePower11850816 : (g^(11850816:Nat)).val = (469301660,1482386720) := by
  exact circle_power_even 5925408 2075542451 1779896548 469301660 1482386720 CirclePower5925408 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1139844744320771097) 469301660 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7388501687524718296) 1482386720 2147483647).mpr (by norm_num))
theorem CirclePower23701632 : (g^(23701632:Nat)).val = (2138802508,1582533611) := by
  exact circle_power_even 11850816 469301660 1482386720 2138802508 1582533611 CirclePower11850816 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1977226339553602800) 2138802508 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1391373096915910400) 1582533611 2147483647).mpr (by norm_num))
theorem CirclePower47403264 : (g^(47403264:Nat)).val = (1061426299,1192392219) := by
  exact circle_power_even 23701632 2138802508 1582533611 1061426299 1192392219 CirclePower23701632 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2070063538282390743) 1061426299 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6769453712402192776) 1192392219 2147483647).mpr (by norm_num))
theorem CirclePower94806528 : (g^(94806528:Nat)).val = (411121391,2093710480) := by
  exact circle_power_even 47403264 1061426299 1192392219 411121391 2093710480 CirclePower47403264 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-295173415722906560) 411121391 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2531272919939134962) 2093710480 2147483647).mpr (by norm_num))
theorem CirclePower189613056 : (g^(189613056:Nat)).val = (2058441813,359110875) := by
  exact circle_power_even 94806528 411121391 2093710480 2058441813 359110875 CirclePower94806528 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-4214602775924055519) 2058441813 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1721538329777755360) 359110875 2147483647).mpr (by norm_num))
theorem CirclePower379226112 : (g^(379226112:Nat)).val = (1708770637,1996096390) := by
  exact circle_power_even 189613056 2058441813 359110875 1708770637 1996096390 CirclePower189613056 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4108222076963461344) 1708770637 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1478417681206032750) 1996096390 2147483647).mpr (by norm_num))
theorem CirclePower3 : (g^(3:Nat)).val = (26,1840308169) := by
  exact circle_power_odd 2 7 777079998 26 1840308169 CirclePower2 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-985346624880816340) 26 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (10430242757) 1840308169 2147483647).mpr (by norm_num))
theorem CirclePower6 : (g^(6:Nat)).val = (1351,1206744320) := by
  exact circle_power_even 3 26 1840308169 1351 1206744320 CirclePower3 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3386734156888131885) 1351 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (95696024788) 1206744320 2147483647).mpr (by norm_num))
theorem CirclePower12 : (g^(12:Nat)).val = (3650401,742976494) := by
  exact circle_power_even 6 1351 1206744320 3650401 742976494 CirclePower6 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1456231853850437199) 3650401 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3260623152640) 742976494 2147483647).mpr (by norm_num))
theorem CirclePower13 : (g^(13:Nat)).val = (13623482,287907154) := by
  exact circle_power_odd 12 3650401 742976494 13623482 287907154 CirclePower12 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-942102978595787760) 13623482 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4628753112644011) 287907154 2147483647).mpr (by norm_num))
theorem CirclePower26 : (g^(26:Nat)).val = (1680257403,1306646628) := by
  exact circle_power_even 13 13623482 287907154 1680257403 1306646628 CirclePower13 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-82704930062575392) 1680257403 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7844595860380456) 1306646628 2147483647).mpr (by norm_num))
theorem CirclePower27 : (g^(27:Nat)).val = (786540561,1772609839) := by
  exact circle_power_odd 26 1680257403 1306646628 786540561 1772609839 CirclePower26 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1656843369426568038) 786540561 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2130586255300568925) 1772609839 2147483647).mpr (by norm_num))
theorem CirclePower54 : (g^(54:Nat)).val = (315105149,1708968384) := by
  exact circle_power_even 27 786540561 1772609839 315105149 1708968384 CirclePower27 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2523499587221411200) 315105149 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2788459074402359358) 1708968384 2147483647).mpr (by norm_num))
theorem CirclePower108 : (g^(108:Nat)).val = (467798412,1281237586) := by
  exact circle_power_even 54 315105149 1708968384 467798412 1281237586 CirclePower54 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2821281682585259255) 467798412 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1077009474553218432) 1281237586 2147483647).mpr (by norm_num))
theorem CirclePower109 : (g^(109:Nat)).val = (584812917,431696491) := by
  exact circle_power_odd 108 467798412 1281237586 584812917 431696491 CirclePower108 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1624624406184382454) 584812917 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (593173919759100248) 431696491 2147483647).mpr (by norm_num))
theorem CirclePower218 : (g^(218:Nat)).val = (720704015,1704001039) := by
  exact circle_power_even 109 584812917 431696491 720704015 1704001039 CirclePower109 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (155644287548335808) 720704015 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (504923368320748494) 1704001039 2147483647).mpr (by norm_num))
theorem CirclePower436 : (g^(436:Nat)).val = (416123875,1134162993) := by
  exact circle_power_even 218 720704015 1704001039 416123875 1134162993 CirclePower218 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2384205263675959296) 416123875 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2456160780742943170) 1134162993 2147483647).mpr (by norm_num))
theorem CirclePower872 : (g^(872:Nat)).val = (1436111776,1927355740) := by
  exact circle_power_even 436 416123875 1134162993 1436111776 1927355740 CirclePower436 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1113166615345702424) 1436111776 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (943904599057515750) 1927355740 2147483647).mpr (by norm_num))
theorem CirclePower873 : (g^(873:Nat)).val = (1716807990,1041267971) := by
  exact circle_power_odd 872 1436111776 1927355740 1716807990 1041267971 CirclePower872 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2443909862574690468) 1716807990 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1821006714972239128) 1041267971 2147483647).mpr (by norm_num))
theorem CirclePower1746 : (g^(1746:Nat)).val = (553135481,112547373) := by
  exact circle_power_even 873 1716807990 1041267971 553135481 112547373 CirclePower873 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1863190687097383259) 553135481 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3575314344687776580) 112547373 2147483647).mpr (by norm_num))
theorem CirclePower1747 : (g^(1747:Nat)).val = (918219561,1646583703) := by
  exact circle_power_odd 1746 553135481 112547373 918219561 1646583703 CirclePower1746 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-142711398505320017) 918219561 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (701382329853886609) 1646583703 2147483647).mpr (by norm_num))
theorem CirclePower3494 : (g^(3494:Nat)).val = (1711155168,296261838) := by
  exact circle_power_even 1747 918219561 1646583703 1711155168 296261838 CirclePower1747 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1868110728782159488) 1711155168 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3023850729836828766) 296261838 2147483647).mpr (by norm_num))
theorem CirclePower6988 : (g^(6988:Nat)).val = (1878402855,646340036) := by
  exact circle_power_even 3494 1711155168 296261838 1878402855 646340036 CirclePower3494 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2840280932317969980) 1878402855 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1013899950349757568) 646340036 2147483647).mpr (by norm_num))
theorem CirclePower6989 : (g^(6989:Nat)).val = (80423933,2073528578) := by
  exact circle_power_odd 6988 1878402855 646340036 80423933 2073528578 CirclePower6988 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-819566803569439918) 80423933 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2381837029789634737) 2073528578 2147483647).mpr (by norm_num))
theorem CirclePower13978 : (g^(13978:Nat)).val = (1710611083,335105053) := by
  exact circle_power_even 6989 80423933 2073528578 1710611083 335105053 CirclePower6989 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-4293052754783513595) 1710611083 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (333522646861314548) 335105053 2147483647).mpr (by norm_num))
theorem CirclePower27956 : (g^(27956:Nat)).val = (263043369,2007904807) := by
  exact circle_power_even 13978 1710611083 335105053 263043369 2007904807 CirclePower13978 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2813894880736300080) 263043369 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1146468835262204798) 2007904807 2147483647).mpr (by norm_num))
theorem CirclePower27957 : (g^(27957:Nat)).val = (2045171604,994026339) := by
  exact circle_power_odd 27956 263043369 2007904807 2045171604 994026339 CirclePower27956 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2546047034208446423) 2045171604 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (333542105869561301) 994026339 2147483647).mpr (by norm_num))
theorem CirclePower55914 : (g^(55914:Nat)).val = (1596193512,46348710) := by
  exact circle_power_even 27957 2045171604 994026339 1596193512 46348710 CirclePower27957 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3194638527182189895) 1596193512 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4065908884301755512) 46348710 2147483647).mpr (by norm_num))
theorem CirclePower111828 : (g^(111828:Nat)).val = (270715291,1240468490) := by
  exact circle_power_even 55914 1596193512 46348710 270715291 1240468490 CirclePower55914 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2545685524832230044) 270715291 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (147963020383139040) 1240468490 2147483647).mpr (by norm_num))
theorem CirclePower223656 : (g^(223656:Nat)).val = (468909927,14842766) := by
  exact circle_power_even 111828 270715291 1240468490 468909927 14842766 CirclePower111828 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1465475305901665419) 468909927 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (671627576493361180) 14842766 2147483647).mpr (by norm_num))
theorem CirclePower447312 : (g^(447312:Nat)).val = (994662655,1967077454) := by
  exact circle_power_even 223656 468909927 14842766 994662655 1967077454 CirclePower223656 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (219656211936614573) 994662655 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (13919840643076164) 1967077454 2147483647).mpr (by norm_num))
theorem CirclePower447313 : (g^(447313:Nat)).val = (1147349347,1614684650) := by
  exact circle_power_odd 447312 994662655 1967077454 1147349347 1614684650 CirclePower447312 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2494277466439413332) 1147349347 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1261244010370724973) 1614684650 2147483647).mpr (by norm_num))
theorem CirclePower894626 : (g^(894626:Nat)).val = (194578984,1220432222) := by
  exact circle_power_even 447313 1147349347 1614684650 194578984 1220432222 CirclePower447313 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1290795994884296091) 194578984 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3705214757576847100) 1220432222 2147483647).mpr (by norm_num))
theorem CirclePower1789252 : (g^(1789252:Nat)).val = (713577969,2103406049) := by
  exact circle_power_even 894626 194578984 1220432222 713577969 2103406049 CirclePower894626 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1451593827481385028) 713577969 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (474940923595244896) 2103406049 2147483647).mpr (by norm_num))
theorem CirclePower3578504 : (g^(3578504:Nat)).val = (504884475,1392901858) := by
  exact circle_power_even 1789252 713577969 2103406049 504884475 1392901858 CirclePower1789252 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3915123489127625440) 504884475 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3001888432855468962) 1392901858 2147483647).mpr (by norm_num))
theorem CirclePower7157008 : (g^(7157008:Nat)).val = (387576654,1196972089) := by
  exact circle_power_even 3578504 504884475 1392901858 387576654 1196972089 CirclePower3578504 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1685267252923826539) 387576654 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1406509046605709100) 1196972089 2147483647).mpr (by norm_num))
theorem CirclePower14314016 : (g^(14314016:Nat)).val = (1766394092,1144301101) := by
  exact circle_power_even 7157008 387576654 1196972089 1766394092 1144301101 CirclePower7157008 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1282526519119188205) 1766394092 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (927836874372020412) 1144301101 2147483647).mpr (by norm_num))
theorem CirclePower28628032 : (g^(28628032:Nat)).val = (184757183,726886698) := by
  exact circle_power_even 14314016 1766394092 1144301101 184757183 726886698 CirclePower14314016 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1810723078502692263) 184757183 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4042573408550990584) 726886698 2147483647).mpr (by norm_num))
theorem CirclePower57256064 : (g^(57256064:Nat)).val = (1909229618,1178305605) := by
  exact circle_power_even 28628032 184757183 726886698 1909229618 1178305605 CirclePower28628032 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-494229055059247715) 1909229618 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (268595077365303468) 1178305605 2147483647).mpr (by norm_num))
theorem CirclePower114512128 : (g^(114512128:Nat)).val = (1117987358,1621263273) := by
  exact circle_power_even 57256064 1909229618 1178305605 1117987358 1621263273 CirclePower57256064 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2256753635474009899) 1117987358 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4499311920242817780) 1621263273 2147483647).mpr (by norm_num))
theorem CirclePower229024256 : (g^(229024256:Nat)).val = (585239863,48474318) := by
  exact circle_power_even 114512128 1117987358 1621263273 585239863 48474318 CirclePower114512128 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1378598867730852365) 585239863 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3625103686407405468) 48474318 2147483647).mpr (by norm_num))
theorem CirclePower458048512 : (g^(458048512:Nat)).val = (1989709848,574790326) := by
  exact circle_power_even 229024256 585239863 48474318 1989709848 574790326 CirclePower229024256 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (340155937738693645) 1989709848 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (56738206450676868) 574790326 2147483647).mpr (by norm_num))
theorem CirclePower916097024 : (g^(916097024:Nat)).val = (1996096390,438713010) := by
  exact circle_power_even 458048512 1989709848 574790326 1996096390 438713010 CirclePower458048512 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3628561360364996828) 1996096390 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2287331944354660896) 438713010 2147483647).mpr (by norm_num))
theorem CirclePower758452224 : (g^(758452224:Nat)).val = (1330212365,1314242217) := by
  exact circle_power_even 379226112 1708770637 1996096390 1330212365 1314242217 CirclePower379226112 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1064503708297646331) 1330212365 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6821741799707400860) 1314242217 2147483647).mpr (by norm_num))
theorem SecondGeometry00X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨44212,by omega⟩ = (1708770637 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(379226112:Int)) = _
  exact circle_nat_coordinate 379226112 _ _ CirclePower379226112
#print axioms SecondGeometry00X0
theorem SecondGeometry00X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨44214,by omega⟩ = (1996096390 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(916097024:Int)) = _
  exact circle_nat_coordinate 916097024 _ _ CirclePower916097024
#print axioms SecondGeometry00X1
theorem SecondGeometry00X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨22106,by omega⟩ = (1330212365 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point
  change AspisCircleGroupOrder.X (g^(758452224:Int)) = _
  exact circle_nat_coordinate 758452224 _ _ CirclePower758452224
#print axioms SecondGeometry00X2
end AspisRefine.PinnedArithmetic
