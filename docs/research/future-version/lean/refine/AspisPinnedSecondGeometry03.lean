import AspisPinnedSecondGeometry02
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisCircleGroupOrder
theorem CirclePower8 : (g^(8:Nat)).val = (18817,1720333214) := by
  exact circle_power_even 4 97 141701737 18817 1720333214 CirclePower4 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-20079382268807760) 18817 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (27490136978) 1720333214 2147483647).mpr (by norm_num))
theorem CirclePower9 : (g^(9:Nat)).val = (70226,780854355) := by
  exact circle_power_odd 8 18817 1720333214 70226 780854355 CirclePower8 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2181402854851551488) 70226 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (23863619139819) 780854355 2147483647).mpr (by norm_num))
theorem CirclePower18 : (g^(18:Nat)).val = (1273447563,566016170) := by
  exact circle_power_even 9 70226 780854355 1273447563 566016170 CirclePower9 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-609733518790774949) 1273447563 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (109672555868460) 566016170 2147483647).mpr (by norm_num))
theorem CirclePower36 : (g^(36:Nat)).val = (1215140682,1809443407) := by
  exact circle_power_even 18 1273447563 566016170 1215140682 1809443407 CirclePower18 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1301294391009170069) 1215140682 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1441583824610187420) 1809443407 2147483647).mpr (by norm_num))
theorem CirclePower37 : (g^(37:Nat)).val = (1116134331,706674503) := by
  exact circle_power_odd 36 1215140682 1809443407 1116134331 706674503 CirclePower36 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2294395630695119597) 1116134331 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1540812755003170100) 706674503 2147483647).mpr (by norm_num))
theorem CirclePower74 : (g^(74:Nat)).val = (635582094,405349503) := by
  exact circle_power_even 37 1116134331 706674503 635582094 405349503 CirclePower37 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (746366991646520552) 635582094 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1577487347281324986) 405349503 2147483647).mpr (by norm_num))
theorem CirclePower148 : (g^(148:Nat)).val = (1797069868,1569931230) := by
  exact circle_power_even 74 635582094 405349503 1797069868 1569931230 CirclePower74 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (239656378631077827) 1797069868 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (515265771837198564) 1569931230 2147483647).mpr (by norm_num))
theorem CirclePower149 : (g^(149:Nat)).val = (1021562393,1112546712) := by
  exact circle_power_odd 148 1797069868 1569931230 1021562393 1112546712 CirclePower148 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1990691357342792554) 1021562393 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2278705842520911824) 1112546712 2147483647).mpr (by norm_num))
theorem CirclePower298 : (g^(298:Nat)).val = (1987234348,1575849251) := by
  exact circle_power_even 149 1021562393 1112546712 1987234348 1575849251 CirclePower149 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-194170463590124495) 1987234348 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2273071762870003632) 1575849251 2147483647).mpr (by norm_num))
theorem CirclePower299 : (g^(299:Nat)).val = (416565636,1037762693) := by
  exact circle_power_odd 298 1987234348 1575849251 416565636 1037762693 CirclePower298 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1998195477559225877) 416565636 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2519836651487394906) 1037762693 2147483647).mpr (by norm_num))
theorem CirclePower598 : (g^(598:Nat)).val = (958074729,342601689) := by
  exact circle_power_even 299 416565636 1037762693 958074729 342601689 CirclePower299 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-903424477886527753) 958074729 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (864592552453235496) 342601689 2147483647).mpr (by norm_num))
theorem CirclePower1196 : (g^(1196:Nat)).val = (958083333,720386296) := by
  exact circle_power_even 598 958074729 342601689 958083333 720386296 CirclePower598 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (800531269042770720) 958083333 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (656476040687234562) 720386296 2147483647).mpr (by norm_num))
theorem CirclePower2392 : (g^(2392:Nat)).val = (1742098191,1037130408) := by
  exact circle_power_even 1196 958083333 720386296 1742098191 1037130408 CirclePower1196 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (398967257507789273) 1742098191 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1380380207038409136) 1037130408 2147483647).mpr (by norm_num))
theorem CirclePower2393 : (g^(2393:Nat)).val = (1345860587,1587084203) := by
  exact circle_power_odd 2392 1742098191 1037130408 1345860587 1587084203 CirclePower2392 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1315093615852617402) 1345860587 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2209001105089173009) 1587084203 2147483647).mpr (by norm_num))
theorem CirclePower4786 : (g^(4786:Nat)).val = (658220696,310803234) := by
  exact circle_power_even 2393 1345860587 1587084203 658220696 310803234 CirclePower2393 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-707495547772160640) 658220696 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4271988154136014322) 310803234 2147483647).mpr (by norm_num))
theorem CirclePower9572 : (g^(9572:Nat)).val = (620748577,275351451) := by
  exact circle_power_even 4786 658220696 310803234 620748577 275351451 CirclePower4786 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (336655834377865660) 620748577 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (409154242005061728) 275351451 2147483647).mpr (by norm_num))
theorem CirclePower19144 : (g^(19144:Nat)).val = (836034175,1572600301) := by
  exact circle_power_even 9572 620748577 275351451 836034175 1572600301 CirclePower9572 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (309510374279719528) 836034175 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (341848042766270454) 1572600301 2147483647).mpr (by norm_num))
theorem CirclePower38288 : (g^(38288:Nat)).val = (1782431416,2038215945) := by
  exact circle_power_even 19144 836034175 1572600301 1782431416 2038215945 CirclePower19144 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1774118564937359976) 1782431416 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2629495190502573350) 2038215945 2147483647).mpr (by norm_num))
theorem CirclePower38289 : (g^(38289:Nat)).val = (66354322,1648386059) := by
  exact circle_power_odd 38288 1782431416 2038215945 66354322 1648386059 CirclePower38288 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2584481912522254903) 66354322 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2260144113251063258) 1648386059 2147483647).mpr (by norm_num))
theorem CirclePower76578 : (g^(76578:Nat)).val = (1041897515,1266847159) := by
  exact circle_power_even 38289 66354322 1648386059 1041897515 1266847159 CirclePower38289 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2712773703457471797) 1041897515 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (218755078678393996) 1266847159 2147483647).mpr (by norm_num))
theorem CirclePower153156 : (g^(153156:Nat)).val = (977979368,249507409) := by
  exact circle_power_even 76578 1041897515 1266847159 977979368 249507409 CirclePower76578 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-519351292503196056) 977979368 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2639849813693819770) 249507409 2147483647).mpr (by norm_num))
theorem CirclePower306312 : (g^(306312:Nat)).val = (1368188468,1994752842) := by
  exact circle_power_even 153156 977979368 249507409 1368188468 1994752842 CirclePower153156 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (894189697087786143) 1368188468 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (488026196330275024) 1994752842 2147483647).mpr (by norm_num))
theorem CirclePower612624 : (g^(612624:Nat)).val = (1739379205,966167027) := by
  exact circle_power_even 306312 1368188468 1994752842 1739379205 966167027 CirclePower306312 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2107099216698889940) 1739379205 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5458395669869252112) 966167027 2147483647).mpr (by norm_num))
theorem CirclePower1225248 : (g^(1225248:Nat)).val = (2046459613,382735) := by
  exact circle_power_even 612624 1739379205 966167027 2046459613 382735 CirclePower612624 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2091961294724413296) 2046459613 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3361061670640947070) 382735 2147483647).mpr (by norm_num))
theorem CirclePower2450496 : (g^(2450496:Nat)).val = (1233099190,18822490) := by
  exact circle_power_even 1225248 2046459613 382735 1233099190 18822490 CirclePower1225248 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4187996801154029544) 1233099190 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1566503439963110) 18822490 2147483647).mpr (by norm_num))
theorem CirclePower4900992 : (g^(4900992:Nat)).val = (707145686,716916082) := by
  exact circle_power_even 2450496 1233099190 18822490 707145686 716916082 CirclePower2450496 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1520179326248856000) 707145686 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (46419994345566200) 716916082 2147483647).mpr (by norm_num))
theorem CirclePower9801984 : (g^(9801984:Nat)).val = (78824281,1452563276) := by
  exact circle_power_even 4900992 707145686 716916082 78824281 1452563276 CirclePower4900992 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-13913647401820128) 78824281 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1013928229220644504) 1452563276 2147483647).mpr (by norm_num))
theorem CirclePower19603968 : (g^(19603968:Nat)).val = (167884189,306732399) := by
  exact circle_power_even 9801984 78824281 1452563276 167884189 306732399 CirclePower9801984 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2103726803508685215) 167884189 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (228994511675409112) 306732399 2147483647).mpr (by norm_num))
theorem CirclePower39207936 : (g^(39207936:Nat)).val = (1639140701,714824642) := by
  exact circle_power_even 19603968 167884189 306732399 1639140701 714824642 CirclePower19603968 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-65899663680107480) 1639140701 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (102991040092278822) 714824642 2147483647).mpr (by norm_num))
theorem CirclePower78415872 : (g^(78415872:Nat)).val = (402890857,6960140) := by
  exact circle_power_even 39207936 1639140701 714824642 402890857 6960140 CirclePower39207936 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2175807968864343237) 402890857 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2343396329559908084) 6960140 2147483647).mpr (by norm_num))
theorem CirclePower72 : (g^(72:Nat)).val = (360409545,241565342) := by
  exact circle_power_even 36 1215140682 1809443407 360409545 241565342 CirclePower36 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1797518566084342525) 360409545 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4397456591244767148) 241565342 2147483647).mpr (by norm_num))
theorem CirclePower73 : (g^(73:Nat)).val = (1859610645,698599623) := by
  exact circle_power_odd 72 360409545 241565342 1859610645 698599623 CirclePower72 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-306307708962219376) 1859610645 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (457003564665181219) 698599623 2147483647).mpr (by norm_num))
theorem CirclePower146 : (g^(146:Nat)).val = (1394961978,1918912426) := by
  exact circle_power_even 73 1859610645 698599623 1394961978 1918912426 CirclePower73 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2970110317741573896) 1394961978 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2598246591047573670) 1918912426 2147483647).mpr (by norm_num))
theorem CirclePower292 : (g^(292:Nat)).val = (1014560274,418534048) := by
  exact circle_power_even 146 1394961978 1918912426 1014560274 418534048 CirclePower146 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1736305978591532992) 1014560274 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5353619746763477256) 418534048 2147483647).mpr (by norm_num))
theorem CirclePower293 : (g^(293:Nat)).val = (544209909,805215206) := by
  exact circle_power_odd 292 1014560274 418534048 544209909 805215206 CirclePower292 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-530706119162928956) 544209909 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1286474423415187598) 805215206 2147483647).mpr (by norm_num))
theorem CirclePower586 : (g^(586:Nat)).val = (2102489303,1825747639) := by
  exact circle_power_even 293 544209909 805215206 2102489303 1825747639 CirclePower293 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-352207102919834155) 2102489303 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (876412187965352508) 1825747639 2147483647).mpr (by norm_num))
theorem CirclePower1172 : (g^(1172:Nat)).val = (351809933,1227640569) := by
  exact circle_power_even 586 2102489303 1825747639 351809933 1227640569 CirclePower586 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1087106827915351488) 351809933 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7677229761950011234) 1227640569 2147483647).mpr (by norm_num))
theorem CirclePower1173 : (g^(1173:Nat)).val = (386557780,1692411768) := by
  exact circle_power_odd 1172 351809933 1227640569 386557780 1692411768 CirclePower1172 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1556662755182827421) 386557780 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (446099156948118997) 1692411768 2147483647).mpr (by norm_num))
theorem CirclePower2346 : (g^(2346:Nat)).val = (819258132,1552771794) := by
  exact circle_power_even 1173 386557780 1692411768 819258132 1552771794 CirclePower1173 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2714830675186357424) 819258132 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1308429871767910080) 1552771794 2147483647).mpr (by norm_num))
theorem CirclePower2347 : (g^(2347:Nat)).val = (201520986,1983206721) := by
  exact circle_power_odd 2346 819258132 1552771794 201520986 1983206721 CirclePower2346 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1968932991574404198) 201520986 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1038829000570438224) 1983206721 2147483647).mpr (by norm_num))
theorem CirclePower4694 : (g^(4694:Nat)).val = (2064561195,188144183) := by
  exact circle_power_even 2347 201520986 1983206721 2064561195 188144183 CirclePower2347 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3892498190421159645) 2064561195 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (799315547715493812) 188144183 2147483647).mpr (by norm_num))
theorem CirclePower9388 : (g^(9388:Nat)).val = (2006812248,887006573) := by
  exact circle_power_even 4694 2064561195 188144183 2006812248 887006573 CirclePower4694 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4227014694303090536) 2006812248 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (776870358573557370) 887006573 2147483647).mpr (by norm_num))
theorem CirclePower18776 : (g^(18776:Nat)).val = (477088720,247591856) := by
  exact circle_power_even 9388 2006812248 887006573 477088720 247591856 CirclePower9388 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3240514738177609175) 477088720 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3560111309505812208) 247591856 2147483647).mpr (by norm_num))
theorem CirclePower18777 : (g^(18777:Nat)).val = (650841006,1781086138) := by
  exact circle_power_odd 18776 477088720 247591856 650841006 1781086138 CirclePower18776 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-313949399732336048) 650841006 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (604954138075120272) 1781086138 2147483647).mpr (by norm_num))
theorem CirclePower37554 : (g^(37554:Nat)).val = (1954313875,874972171) := by
  exact circle_power_even 18777 650841006 1781086138 1954313875 874972171 CirclePower18777 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2748673815884663008) 1954313875 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2318407787657149656) 874972171 2147483647).mpr (by norm_num))
theorem CirclePower75108 : (g^(75108:Nat)).val = (1856753843,505211950) := by
  exact circle_power_even 37554 1954313875 874972171 1856753843 505211950 CirclePower37554 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3053766421993062384) 1856753843 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3419940508048345250) 505211950 2147483647).mpr (by norm_num))
theorem CirclePower150216 : (g^(150216:Nat)).val = (1508582651,1573098940) := by
  exact circle_power_even 75108 1856753843 505211950 1508582651 1573098940 CirclePower75108 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3192295719072466149) 1508582651 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1876108459384047700) 1573098940 2147483647).mpr (by norm_num))
theorem CirclePower300432 : (g^(300432:Nat)).val = (1588099839,42531642) := by
  exact circle_power_even 150216 1508582651 1573098940 1588099839 42531642 CirclePower150216 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-198818660130935799) 1588099839 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4746299538380979880) 42531642 2147483647).mpr (by norm_num))
theorem CirclePower300433 : (g^(300433:Nat)).val = (531617053,238133417) := by
  exact circle_power_odd 300432 1588099839 42531642 531617053 238133417 CirclePower300432 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-53930621731403688) 531617053 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2013729372041459781) 238133417 2147483647).mpr (by norm_num))
theorem CirclePower600866 : (g^(600866:Nat)).val = (969851929,1756145938) := by
  exact circle_power_even 300433 531617053 238133417 969851929 1756145938 CirclePower300433 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (225909166748308920) 969851929 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (253191570732720202) 1756145938 2147483647).mpr (by norm_num))
theorem CirclePower1201732 : (g^(1201732:Nat)).val = (1427865134,1344309394) := by
  exact circle_power_even 600866 969851929 1756145938 1427865134 1344309394 CirclePower600866 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2143435791368878803) 1427865134 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3406403051149628804) 1344309394 2147483647).mpr (by norm_num))
theorem CirclePower2403464 : (g^(2403464:Nat)).val = (1089975169,2138729869) := by
  exact circle_power_even 1201732 1427865134 1344309394 1089975169 2138729869 CirclePower1201732 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (231631094096190720) 1089975169 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3838985026002537592) 2138729869 2147483647).mpr (by norm_num))
theorem CirclePower4806928 : (g^(4806928:Nat)).val = (59405235,370369970) := by
  exact circle_power_even 2403464 1089975169 2138729869 59405235 370369970 CirclePower2403464 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3386119583516178600) 59405235 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4662324900817245722) 370369970 2147483647).mpr (by norm_num))
theorem CirclePower9613856 : (g^(9613856:Nat)).val = (1186907309,496946540) := by
  exact circle_power_even 4806928 59405235 370369970 1186907309 496946540 CirclePower4806928 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-133644932732395675) 1186907309 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (44003830209585900) 496946540 2147483647).mpr (by norm_num))
theorem CirclePower19227712 : (g^(19227712:Nat)).val = (368984238,1346174750) := by
  exact circle_power_even 9613856 1186907309 496946540 368984238 1346174750 CirclePower9613856 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1161793096539649881) 368984238 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1179658961016521720) 1346174750 2147483647).mpr (by norm_num))
theorem CirclePower38455424 : (g^(38455424:Nat)).val = (1926084874,1502909353) := by
  exact circle_power_even 19227712 368984238 1346174750 1926084874 1502909353 CirclePower19227712 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1676037089645121856) 1926084874 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (993434528687181000) 1502909353 2147483647).mpr (by norm_num))
theorem CirclePower76910848 : (g^(76910848:Nat)).val = (1568039235,1583375650) := by
  exact circle_power_even 38455424 1926084874 1502909353 1568039235 1583375650 CirclePower38455424 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1451066418516717267) 1568039235 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5789461943612853044) 1583375650 2147483647).mpr (by norm_num))
theorem CirclePower153821696 : (g^(153821696:Nat)).val = (32281780,1816352745) := by
  exact circle_power_even 76910848 1568039235 1583375650 32281780 1816352745 CirclePower76910848 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-48331406513537275) 32281780 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4965590285887255500) 1816352745 2147483647).mpr (by norm_num))
theorem CirclePower307643392 : (g^(307643392:Nat)).val = (1418726478,120735976) := by
  exact circle_power_even 153821696 32281780 1816352745 1418726478 120735976 CirclePower153821696 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3298095180949066625) 1418726478 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (117270199432972200) 120735976 2147483647).mpr (by norm_num))
theorem CirclePower615286784 : (g^(615286784:Nat)).val = (6960140,1744592790) := by
  exact circle_power_even 307643392 1418726478 120735976 6960140 1744592790 CirclePower307643392 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1998207643477611908) 6960140 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (342582651996745056) 1744592790 2147483647).mpr (by norm_num))
theorem CirclePower156831744 : (g^(156831744:Nat)).val = (922062500,278760289) := by
  exact circle_power_even 78415872 402890857 6960140 922062500 278760289 CirclePower78415872 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (162272599105374849) 922062500 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5608353538879960) 278760289 2147483647).mpr (by norm_num))
theorem SecondGeometry03X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨39568,by omega⟩ = (402890857 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(78415872:Int)) = _
  exact circle_nat_coordinate 78415872 _ _ CirclePower78415872
#print axioms SecondGeometry03X0
theorem SecondGeometry03X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨39570,by omega⟩ = (6960140 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(615286784:Int)) = _
  exact circle_nat_coordinate 615286784 _ _ CirclePower615286784
#print axioms SecondGeometry03X1
theorem SecondGeometry03X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨19784,by omega⟩ = (922062500 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point
  change AspisCircleGroupOrder.X (g^(156831744:Int)) = _
  exact circle_nat_coordinate 156831744 _ _ CirclePower156831744
#print axioms SecondGeometry03X2
end AspisRefine.PinnedArithmetic
