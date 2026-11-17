import AspisPinnedFirst07Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First07Slot3Cell28 : (word 1876584834 2055993379 1940528235 235043226 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1876584834 2055993379 1940528235 235043226 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First07Slot3Cell27 : (word 1188494642 1970827390 1357993428 1678685915 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1876584834 2055993379 1940528235 235043226 0 0 0 0) = (word 220719042 890586470 365387965 1745412950 575206683 723584923 1924325905 1077894223) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4602935072178705826) 220719042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11736060464605924292) 890586470 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3677802493040067833) 365387965 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7077367831739312702) 1745412950 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2216848814629801114) 575206683 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10546392102817261598) 723584923 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4056274009671422624) 1924325905 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5857023193833714990) 1077894223 2147483647).mpr (by norm_num)
theorem First07Slot3Cell26 : (word 173554512 316031088 772224005 927712359 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 220719042 890586470 365387965 1745412950 575206683 723584923 1924325905 1077894223) = (word 1154748010 36398653 932140479 20676806 1277013511 1447186339 1332099966 297964749) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6932099931738237250) 1154748010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21173845724713594167) 36398653 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1209621941218822338) 932140479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10996842538127735991) 20676806 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2426287676631712357) 1277013511 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15245912483758184031) 1447186339 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-199542441832869611) 1332099966 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9752349653714860061) 297964749 2147483647).mpr (by norm_num)
theorem First07Slot3Cell25 : (word 1103767941 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1154748010 36398653 932140479 20676806 1277013511 1447186339 1332099966 297964749) = (word 651181817 771805566 1394982039 1502592191 442129337 2027906982 101617008 232366644) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4469949418316978264) 651181817 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15513439302119535559) 771805566 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4350336516953128080) 1394982039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9377621229613595416) 1502592191 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5858713069554610874) 442129337 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11837519148837029311) 2027906982 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5062133787367697847) 101617008 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7139170249218377514) 232366644 2147483647).mpr (by norm_num)
theorem First07Slot3Cell24 : (word 528840709 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 651181817 771805566 1394982039 1502592191 442129337 2027906982 101617008 232366644) = (word 1121943286 686410749 1838490976 566105807 1007981458 387986358 1928957112 1003814939) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5477229780117647898) 1121943286 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13903568299045879954) 686410749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1535009049052968301) 1838490976 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10382312893056242090) 566105807 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2607096247970882554) 1007981458 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10476097618321280293) 387986358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-543545894586307342) 1928957112 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10251781782945510827) 1003814939 2147483647).mpr (by norm_num)
theorem First07Slot3Cell23 : (word 259857382 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1121943286 686410749 1838490976 566105807 1007981458 387986358 1928957112 1003814939) = (word 155988108 982412897 1407928098 1185107056 709717595 491267530 249900653 756998561) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3442053133927378526) 155988108 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24185495438812915312) 982412897 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5039131146438187257) 1407928098 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11041475611778147659) 1185107056 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4306558659816947145) 709717595 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17193839833220288848) 491267530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6497153025538269674) 249900653 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9636717516732883603) 756998561 2147483647).mpr (by norm_num)
theorem First07Slot3Cell22 : (word 2010369834 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 155988108 982412897 1407928098 1185107056 709717595 491267530 249900653 756998561) = (word 439289261 212367463 971074259 1063450383 1928659185 377543647 199426699 1828340545) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4769583603571952713) 439289261 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14045574322631780744) 212367463 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8679771447814339) 971074259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7887277078624107936) 1063450383 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3198340173431925803) 1928659185 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9697866282125582300) 377543647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1118607820851696325) 199426699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8128714959264433376) 1828340545 2147483647).mpr (by norm_num)
theorem First07Slot3Cell21 : (word 635573451 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 439289261 212367463 971074259 1063450383 1928659185 377543647 199426699 1828340545) = (word 1317017534 329752410 498006559 842861631 899927824 453350020 1159497174 328863840) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8578915132978171015) 1317017534 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15756400441095858662) 329752410 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1537864465905601268) 498006559 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9009300643595034070) 842861631 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3711222482692890256) 899927824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10975353036924583842) 453350020 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2079478420221522080) 1159497174 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9126518424464932880) 328863840 2147483647).mpr (by norm_num)
theorem First07Slot3Cell20 : (word 1344025244 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1317017534 329752410 498006559 842861631 899927824 453350020 1159497174 328863840) = (word 1422905927 1797724117 925389596 194492041 1552115926 967701337 1395090253 2055062668) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1206608089861741299) 1422905927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14064626114086038005) 1797724117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3595283035724860765) 925389596 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7893685016486458657) 194492041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3770730773126758788) 1552115926 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10592644365332295548) 967701337 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2900291885608702744) 1395090253 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6354930616388764952) 2055062668 2147483647).mpr (by norm_num)
theorem First07Slot3Cell19 : (word 2076686310 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1422905927 1797724117 925389596 194492041 1552115926 967701337 1395090253 2055062668) = (word 226058139 2083777320 1259823346 780392836 1330259694 1413204737 1767921995 1971575484) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5156202186483014464) 226058139 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23317380531438745353) 2083777320 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1531488098093203539) 1259823346 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14070063043446704620) 780392836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1781083900681288787) 1330259694 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19981046116415564757) 1413204737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3646553882222003820) 1767921995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10839044125289599058) 1971575484 2147483647).mpr (by norm_num)
theorem First07Slot3Cell18 : (word 387496641 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 226058139 2083777320 1259823346 780392836 1330259694 1413204737 1767921995 1971575484) = (word 1199408139 36629226 1703570570 721331078 1683709123 786119738 1295356372 1644024487) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7867777826062241652) 1199408139 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27034343797266078206) 36629226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1370628470319262923) 1703570570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15633387213773127124) 721331078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4816445737069296505) 1683709123 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21357718860924421099) 786119738 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2230702599576451440) 1295356372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12964619635569109224) 1644024487 2147483647).mpr (by norm_num)
theorem First07Slot3Cell17 : (word 1815698699 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1199408139 36629226 1703570570 721331078 1683709123 786119738 1295356372 1644024487) = (word 385564272 559913882 1835606846 318934895 1645678472 293850902 1574805450 2050985273) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1636329190839676954) 385564272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23108515095734107006) 559913882 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4519301316718727689) 1835606846 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11629174089037139708) 318934895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1962431149525378577) 1645678472 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16367883647047893033) 293850902 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5646781858787283820) 1574805450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10915010184708078938) 2050985273 2147483647).mpr (by norm_num)
theorem First07Slot3Cell16 : (word 532547515 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 385564272 559913882 1835606846 318934895 1645678472 293850902 1574805450 2050985273) = (word 1682905353 1900650445 543639534 2087811332 1905848871 50031990 1405947830 400893711) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2132446462309627249) 1682905353 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24557022928992041803) 1900650445 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3543348939364124097) 543639534 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11099956134316575340) 2087811332 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-111995975421871706) 1905848871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17198518557548255855) 50031990 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6138920202817595625) 1405947830 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10272052651433251872) 400893711 2147483647).mpr (by norm_num)
theorem First07Slot3Cell15 : (word 1724833867 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1682905353 1900650445 543639534 2087811332 1905848871 50031990 1405947830 400893711) = (word 1691841557 618395602 1399598834 1439033366 358982426 475493724 1834145016 1307054923) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1917359853893903016) 1691841557 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22343599942777644101) 618395602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4576883723750045683) 1399598834 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13780593701020034601) 1439033366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2154212138826795532) 358982426 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17048368552222360474) 475493724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2907597135788579991) 1834145016 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10859608286294829795) 1307054923 2147483647).mpr (by norm_num)
theorem First07Slot3Cell14 : (word 1171709530 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1691841557 618395602 1399598834 1439033366 358982426 475493724 1834145016 1307054923) = (word 94389255 115724416 482574703 1307442878 1502041151 1677852662 783926496 630226526) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2384545854904108116) 94389255 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24434339503588860887) 115724416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2622125239818792808) 482574703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11598071775128501523) 1307442878 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1465900425882860264) 1502041151 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18062043710982419925) 1677852662 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3146707679211360499) 783926496 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10836524352536206180) 630226526 2147483647).mpr (by norm_num)
theorem First07Slot3Cell13 : (word 1152938543 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 94389255 115724416 482574703 1307442878 1502041151 1677852662 783926496 630226526) = (word 342214809 1882899277 1061814301 1507367437 1079287675 113036091 1847799739 437929110) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5847078751842613531) 342214809 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14807823193833396688) 1882899277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-181924771878492327) 1061814301 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10195924436710470537) 1507367437 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1328713500721827005) 1079287675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10310266624427553148) 113036091 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (437940894645841379) 1847799739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9227945309877421528) 437929110 2147483647).mpr (by norm_num)
theorem First07Slot3Cell12 : (word 731882537 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 342214809 1882899277 1061814301 1507367437 1079287675 113036091 1847799739 437929110) = (word 593329927 323988879 398590094 1314402766 1777589713 1055992606 1086762737 1768639917) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-523277882984522764) 593329927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22684582307248998067) 323988879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2202372253526602947) 398590094 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11767615896828920109) 1314402766 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (625153253291188909) 1777589713 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16175400919695624252) 1055992606 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3069730672920948576) 1086762737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9640179145419372021) 1768639917 2147483647).mpr (by norm_num)
theorem First07Slot3Cell11 : (word 1500593224 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 593329927 323988879 398590094 1314402766 1777589713 1055992606 1086762737 1768639917) = (word 26191334 322240582 193090831 1408117126 1287576968 1325476925 1350556574 369162028) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9383766993422560606) 26191334 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19527624214778798780) 322240582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (307969863357698852) 193090831 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11730464543646167760) 1408117126 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3042596031403274374) 1287576968 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14506807023894273017) 1325476925 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (986101818920611548) 1350556574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10552864231627840243) 369162028 2147483647).mpr (by norm_num)
theorem First07Slot3Cell10 : (word 475233043 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 26191334 322240582 193090831 1408117126 1287576968 1325476925 1350556574 369162028) = (word 2136167121 2076112350 1717091260 920742274 2034262809 763827327 285592122 505397260) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4005513861632346600) 2136167121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15829905483774343046) 2076112350 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (139935409159696054) 1717091260 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9966254416594135635) 920742274 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4599018652939657) 2034262809 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10932497447701119866) 763827327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (521815851226763449) 285592122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8455084568367776462) 505397260 2147483647).mpr (by norm_num)
theorem First07Slot3Cell9 : (word 1230153533 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2136167121 2076112350 1717091260 920742274 2034262809 763827327 285592122 505397260) = (word 2113756622 880799460 583867068 484328712 690530511 551531291 319415762 1446609808) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (960193352900724806) 2113756622 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19685638677718699704) 880799460 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5630074437170169085) 583867068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13819568821008880582) 484328712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2450804835824608456) 690530511 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16309600545989002374) 551531291 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5307300439953982094) 319415762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11100235959384512504) 1446609808 2147483647).mpr (by norm_num)
theorem First07Slot3Cell8 : (word 1747836013 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2113756622 880799460 583867068 484328712 690530511 551531291 319415762 1446609808) = (word 1243269717 12660786 1047146670 1413181670 545750136 654006487 1870450719 1130676504) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5004814198341623211) 1243269717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13212229856408544788) 12660786 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1569867438140922994) 1047146670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8737307200876782510) 1413181670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1020503064087717701) 545750136 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12431061549214554009) 654006487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1415895782052086963) 1870450719 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7307593658076835241) 1130676504 2147483647).mpr (by norm_num)
theorem First07Slot3Cell7 : (word 506863115 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1243269717 12660786 1047146670 1413181670 545750136 654006487 1870450719 1130676504) = (word 21754058 1330052216 938125129 1566382046 841050166 807680324 1521295694 539807559) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2326497419935698190) 21754058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22154013204447052080) 1330052216 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2404038704586878555) 938125129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10394870968254797752) 1566382046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1979494572743475343) 841050166 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15634789235065642319) 807680324 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2754474466896079216) 1521295694 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9839886118962607792) 539807559 2147483647).mpr (by norm_num)
theorem First07Slot3Cell6 : (word 2001182100 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 21754058 1330052216 938125129 1566382046 841050166 807680324 1521295694 539807559) = (word 618398135 709606145 494948328 2037222504 523732155 1810053445 1792886971 1351824734) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3718463282436028665) 618398135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20240268233233660300) 709606145 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-108076954468467010) 494948328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11166184184194599345) 2037222504 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1441982120363988242) 523732155 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14263924463534600655) 1810053445 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1175149074005842181) 1792886971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9801660066896951696) 1351824734 2147483647).mpr (by norm_num)
theorem First07Slot3Cell5 : (word 1349000394 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 618398135 709606145 494948328 2037222504 523732155 1810053445 1792886971 1351824734) = (word 1873832209 519940585 1171220481 1091794186 814438697 1585705979 206290175 81526174) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10507203792132205200) 1873832209 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23435200716929010718) 519940585 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2844337379848641648) 1171220481 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13787205985358018416) 1091794186 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3938792514556909821) 814438697 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17650833148341861762) 1585705979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1511064569366413456) 206290175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12599751893114510957) 81526174 2147483647).mpr (by norm_num)
theorem First07Slot3Cell4 : (word 2050339711 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1873832209 519940585 1171220481 1091794186 814438697 1585705979 206290175 81526174) = (word 1503757475 2011543519 1959093329 1018080178 339296082 458884591 1367783396 821265100) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-533535855257549643) 1503757475 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13176683626750525433) 2011543519 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2548848986828487429) 1959093329 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10019306249991436234) 1018080178 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2401214183171659818) 339296082 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10802166770086445833) 458884591 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1934049511447492691) 1367783396 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8923759010486969270) 821265100 2147483647).mpr (by norm_num)
theorem First07Slot3Cell3 : (word 1671948840 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1503757475 2011543519 1959093329 1018080178 339296082 458884591 1367783396 821265100) = (word 1060076097 276668001 658782345 427766771 332858861 735470073 1074695220 2032137715) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (276835156684206602) 1060076097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23447024162498182621) 276668001 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2482198562073420711) 658782345 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12293197666548631462) 427766771 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (726653512371132131) 332858861 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18305815256099700220) 735470073 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3941471298284729773) 1074695220 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10662696073235854022) 2032137715 2147483647).mpr (by norm_num)
theorem First07Slot3Cell2 : (word 1418797189 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1060076097 276668001 658782345 427766771 332858861 735470073 1074695220 2032137715) = (word 2022356173 1937701972 648767301 1320062932 1028360239 647623471 1903544150 1595751214) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7339092081769572470) 2022356173 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16593304985642497633) 1937701972 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-666139466621477913) 648767301 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8413201983014120081) 1320062932 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2965066479674353486) 1028360239 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13564347815724676667) 647623471 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (945984731151083299) 1903544150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7825037932857458200) 1595751214 2147483647).mpr (by norm_num)
theorem First07Slot3Cell1 : (word 1860031569 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2022356173 1937701972 648767301 1320062932 1028360239 647623471 1903544150 1595751214) = (word 1417047784 1334918686 185783682 472982133 41487411 1122728602 24695520 1952952949) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5345988120622401880) 1417047784 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26014283356080350293) 1334918686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1726573669803018828) 185783682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15056486401288330554) 472982133 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-539652585931177335) 41487411 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21673630773934756319) 1122728602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2228580418458603189) 24695520 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11886026691916621273) 1952952949 2147483647).mpr (by norm_num)
theorem First07Slot3Cell0 : (word 2113954916 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1417047784 1334918686 185783682 472982133 41487411 1122728602 24695520 1952952949) = (word 1923051198 694648413 922608806 1147565980 1293503582 1350272050 243475742 1439126377) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12214413094849081665) 1923051198 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11114651906833196112) 694648413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3873434755890393746) 922608806 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8677059287049060533) 1147565980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7381240430505481599) 1293503582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12021853277492550775) 1350272050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2524243984581985746) 243475742 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7471172156406723692) 1439126377 2147483647).mpr (by norm_num)
def First07Slot3Tail29 : List WideExact := []
theorem First07Slot3Horner29 : horner PinnedGamma First07Slot3Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First07Slot3Tail28 : List WideExact := (word 1876584834 2055993379 1940528235 235043226 0 0 0 0) :: First07Slot3Tail29
theorem First07Slot3Horner28 : horner PinnedGamma First07Slot3Tail28 = (word 1876584834 2055993379 1940528235 235043226 0 0 0 0) := by
  rw [First07Slot3Tail28]
  exact horner_step _ _ _ _ _ First07Slot3Horner29 First07Slot3Cell28
def First07Slot3Tail27 : List WideExact := (word 1188494642 1970827390 1357993428 1678685915 0 0 0 0) :: First07Slot3Tail28
theorem First07Slot3Horner27 : horner PinnedGamma First07Slot3Tail27 = (word 220719042 890586470 365387965 1745412950 575206683 723584923 1924325905 1077894223) := by
  rw [First07Slot3Tail27]
  exact horner_step _ _ _ _ _ First07Slot3Horner28 First07Slot3Cell27
def First07Slot3Tail26 : List WideExact := (word 173554512 316031088 772224005 927712359 0 0 0 0) :: First07Slot3Tail27
theorem First07Slot3Horner26 : horner PinnedGamma First07Slot3Tail26 = (word 1154748010 36398653 932140479 20676806 1277013511 1447186339 1332099966 297964749) := by
  rw [First07Slot3Tail26]
  exact horner_step _ _ _ _ _ First07Slot3Horner27 First07Slot3Cell26
def First07Slot3Tail25 : List WideExact := (word 1103767941 0 0 0 0 0 0 0) :: First07Slot3Tail26
theorem First07Slot3Horner25 : horner PinnedGamma First07Slot3Tail25 = (word 651181817 771805566 1394982039 1502592191 442129337 2027906982 101617008 232366644) := by
  rw [First07Slot3Tail25]
  exact horner_step _ _ _ _ _ First07Slot3Horner26 First07Slot3Cell25
def First07Slot3Tail24 : List WideExact := (word 528840709 0 0 0 0 0 0 0) :: First07Slot3Tail25
theorem First07Slot3Horner24 : horner PinnedGamma First07Slot3Tail24 = (word 1121943286 686410749 1838490976 566105807 1007981458 387986358 1928957112 1003814939) := by
  rw [First07Slot3Tail24]
  exact horner_step _ _ _ _ _ First07Slot3Horner25 First07Slot3Cell24
def First07Slot3Tail23 : List WideExact := (word 259857382 0 0 0 0 0 0 0) :: First07Slot3Tail24
theorem First07Slot3Horner23 : horner PinnedGamma First07Slot3Tail23 = (word 155988108 982412897 1407928098 1185107056 709717595 491267530 249900653 756998561) := by
  rw [First07Slot3Tail23]
  exact horner_step _ _ _ _ _ First07Slot3Horner24 First07Slot3Cell23
def First07Slot3Tail22 : List WideExact := (word 2010369834 0 0 0 0 0 0 0) :: First07Slot3Tail23
theorem First07Slot3Horner22 : horner PinnedGamma First07Slot3Tail22 = (word 439289261 212367463 971074259 1063450383 1928659185 377543647 199426699 1828340545) := by
  rw [First07Slot3Tail22]
  exact horner_step _ _ _ _ _ First07Slot3Horner23 First07Slot3Cell22
def First07Slot3Tail21 : List WideExact := (word 635573451 0 0 0 0 0 0 0) :: First07Slot3Tail22
theorem First07Slot3Horner21 : horner PinnedGamma First07Slot3Tail21 = (word 1317017534 329752410 498006559 842861631 899927824 453350020 1159497174 328863840) := by
  rw [First07Slot3Tail21]
  exact horner_step _ _ _ _ _ First07Slot3Horner22 First07Slot3Cell21
def First07Slot3Tail20 : List WideExact := (word 1344025244 0 0 0 0 0 0 0) :: First07Slot3Tail21
theorem First07Slot3Horner20 : horner PinnedGamma First07Slot3Tail20 = (word 1422905927 1797724117 925389596 194492041 1552115926 967701337 1395090253 2055062668) := by
  rw [First07Slot3Tail20]
  exact horner_step _ _ _ _ _ First07Slot3Horner21 First07Slot3Cell20
def First07Slot3Tail19 : List WideExact := (word 2076686310 0 0 0 0 0 0 0) :: First07Slot3Tail20
theorem First07Slot3Horner19 : horner PinnedGamma First07Slot3Tail19 = (word 226058139 2083777320 1259823346 780392836 1330259694 1413204737 1767921995 1971575484) := by
  rw [First07Slot3Tail19]
  exact horner_step _ _ _ _ _ First07Slot3Horner20 First07Slot3Cell19
def First07Slot3Tail18 : List WideExact := (word 387496641 0 0 0 0 0 0 0) :: First07Slot3Tail19
theorem First07Slot3Horner18 : horner PinnedGamma First07Slot3Tail18 = (word 1199408139 36629226 1703570570 721331078 1683709123 786119738 1295356372 1644024487) := by
  rw [First07Slot3Tail18]
  exact horner_step _ _ _ _ _ First07Slot3Horner19 First07Slot3Cell18
def First07Slot3Tail17 : List WideExact := (word 1815698699 0 0 0 0 0 0 0) :: First07Slot3Tail18
theorem First07Slot3Horner17 : horner PinnedGamma First07Slot3Tail17 = (word 385564272 559913882 1835606846 318934895 1645678472 293850902 1574805450 2050985273) := by
  rw [First07Slot3Tail17]
  exact horner_step _ _ _ _ _ First07Slot3Horner18 First07Slot3Cell17
def First07Slot3Tail16 : List WideExact := (word 532547515 0 0 0 0 0 0 0) :: First07Slot3Tail17
theorem First07Slot3Horner16 : horner PinnedGamma First07Slot3Tail16 = (word 1682905353 1900650445 543639534 2087811332 1905848871 50031990 1405947830 400893711) := by
  rw [First07Slot3Tail16]
  exact horner_step _ _ _ _ _ First07Slot3Horner17 First07Slot3Cell16
def First07Slot3Tail15 : List WideExact := (word 1724833867 0 0 0 0 0 0 0) :: First07Slot3Tail16
theorem First07Slot3Horner15 : horner PinnedGamma First07Slot3Tail15 = (word 1691841557 618395602 1399598834 1439033366 358982426 475493724 1834145016 1307054923) := by
  rw [First07Slot3Tail15]
  exact horner_step _ _ _ _ _ First07Slot3Horner16 First07Slot3Cell15
def First07Slot3Tail14 : List WideExact := (word 1171709530 0 0 0 0 0 0 0) :: First07Slot3Tail15
theorem First07Slot3Horner14 : horner PinnedGamma First07Slot3Tail14 = (word 94389255 115724416 482574703 1307442878 1502041151 1677852662 783926496 630226526) := by
  rw [First07Slot3Tail14]
  exact horner_step _ _ _ _ _ First07Slot3Horner15 First07Slot3Cell14
def First07Slot3Tail13 : List WideExact := (word 1152938543 0 0 0 0 0 0 0) :: First07Slot3Tail14
theorem First07Slot3Horner13 : horner PinnedGamma First07Slot3Tail13 = (word 342214809 1882899277 1061814301 1507367437 1079287675 113036091 1847799739 437929110) := by
  rw [First07Slot3Tail13]
  exact horner_step _ _ _ _ _ First07Slot3Horner14 First07Slot3Cell13
def First07Slot3Tail12 : List WideExact := (word 731882537 0 0 0 0 0 0 0) :: First07Slot3Tail13
theorem First07Slot3Horner12 : horner PinnedGamma First07Slot3Tail12 = (word 593329927 323988879 398590094 1314402766 1777589713 1055992606 1086762737 1768639917) := by
  rw [First07Slot3Tail12]
  exact horner_step _ _ _ _ _ First07Slot3Horner13 First07Slot3Cell12
def First07Slot3Tail11 : List WideExact := (word 1500593224 0 0 0 0 0 0 0) :: First07Slot3Tail12
theorem First07Slot3Horner11 : horner PinnedGamma First07Slot3Tail11 = (word 26191334 322240582 193090831 1408117126 1287576968 1325476925 1350556574 369162028) := by
  rw [First07Slot3Tail11]
  exact horner_step _ _ _ _ _ First07Slot3Horner12 First07Slot3Cell11
def First07Slot3Tail10 : List WideExact := (word 475233043 0 0 0 0 0 0 0) :: First07Slot3Tail11
theorem First07Slot3Horner10 : horner PinnedGamma First07Slot3Tail10 = (word 2136167121 2076112350 1717091260 920742274 2034262809 763827327 285592122 505397260) := by
  rw [First07Slot3Tail10]
  exact horner_step _ _ _ _ _ First07Slot3Horner11 First07Slot3Cell10
def First07Slot3Tail9 : List WideExact := (word 1230153533 0 0 0 0 0 0 0) :: First07Slot3Tail10
theorem First07Slot3Horner9 : horner PinnedGamma First07Slot3Tail9 = (word 2113756622 880799460 583867068 484328712 690530511 551531291 319415762 1446609808) := by
  rw [First07Slot3Tail9]
  exact horner_step _ _ _ _ _ First07Slot3Horner10 First07Slot3Cell9
def First07Slot3Tail8 : List WideExact := (word 1747836013 0 0 0 0 0 0 0) :: First07Slot3Tail9
theorem First07Slot3Horner8 : horner PinnedGamma First07Slot3Tail8 = (word 1243269717 12660786 1047146670 1413181670 545750136 654006487 1870450719 1130676504) := by
  rw [First07Slot3Tail8]
  exact horner_step _ _ _ _ _ First07Slot3Horner9 First07Slot3Cell8
def First07Slot3Tail7 : List WideExact := (word 506863115 0 0 0 0 0 0 0) :: First07Slot3Tail8
theorem First07Slot3Horner7 : horner PinnedGamma First07Slot3Tail7 = (word 21754058 1330052216 938125129 1566382046 841050166 807680324 1521295694 539807559) := by
  rw [First07Slot3Tail7]
  exact horner_step _ _ _ _ _ First07Slot3Horner8 First07Slot3Cell7
def First07Slot3Tail6 : List WideExact := (word 2001182100 0 0 0 0 0 0 0) :: First07Slot3Tail7
theorem First07Slot3Horner6 : horner PinnedGamma First07Slot3Tail6 = (word 618398135 709606145 494948328 2037222504 523732155 1810053445 1792886971 1351824734) := by
  rw [First07Slot3Tail6]
  exact horner_step _ _ _ _ _ First07Slot3Horner7 First07Slot3Cell6
def First07Slot3Tail5 : List WideExact := (word 1349000394 0 0 0 0 0 0 0) :: First07Slot3Tail6
theorem First07Slot3Horner5 : horner PinnedGamma First07Slot3Tail5 = (word 1873832209 519940585 1171220481 1091794186 814438697 1585705979 206290175 81526174) := by
  rw [First07Slot3Tail5]
  exact horner_step _ _ _ _ _ First07Slot3Horner6 First07Slot3Cell5
def First07Slot3Tail4 : List WideExact := (word 2050339711 0 0 0 0 0 0 0) :: First07Slot3Tail5
theorem First07Slot3Horner4 : horner PinnedGamma First07Slot3Tail4 = (word 1503757475 2011543519 1959093329 1018080178 339296082 458884591 1367783396 821265100) := by
  rw [First07Slot3Tail4]
  exact horner_step _ _ _ _ _ First07Slot3Horner5 First07Slot3Cell4
def First07Slot3Tail3 : List WideExact := (word 1671948840 0 0 0 0 0 0 0) :: First07Slot3Tail4
theorem First07Slot3Horner3 : horner PinnedGamma First07Slot3Tail3 = (word 1060076097 276668001 658782345 427766771 332858861 735470073 1074695220 2032137715) := by
  rw [First07Slot3Tail3]
  exact horner_step _ _ _ _ _ First07Slot3Horner4 First07Slot3Cell3
def First07Slot3Tail2 : List WideExact := (word 1418797189 0 0 0 0 0 0 0) :: First07Slot3Tail3
theorem First07Slot3Horner2 : horner PinnedGamma First07Slot3Tail2 = (word 2022356173 1937701972 648767301 1320062932 1028360239 647623471 1903544150 1595751214) := by
  rw [First07Slot3Tail2]
  exact horner_step _ _ _ _ _ First07Slot3Horner3 First07Slot3Cell2
def First07Slot3Tail1 : List WideExact := (word 1860031569 0 0 0 0 0 0 0) :: First07Slot3Tail2
theorem First07Slot3Horner1 : horner PinnedGamma First07Slot3Tail1 = (word 1417047784 1334918686 185783682 472982133 41487411 1122728602 24695520 1952952949) := by
  rw [First07Slot3Tail1]
  exact horner_step _ _ _ _ _ First07Slot3Horner2 First07Slot3Cell1
def First07Slot3Tail0 : List WideExact := (word 2113954916 0 0 0 0 0 0 0) :: First07Slot3Tail1
theorem First07Slot3Horner0 : horner PinnedGamma First07Slot3Tail0 = (word 1923051198 694648413 922608806 1147565980 1293503582 1350272050 243475742 1439126377) := by
  rw [First07Slot3Tail0]
  exact horner_step _ _ _ _ _ First07Slot3Horner1 First07Slot3Cell0
theorem First07Slot3Spine : List.ofFn First07Slot3 = First07Slot3Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First07Slot3Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨202807,by omega⟩ : Fin 262144) 3) = (word 1923051198 694648413 922608806 1147565980 1293503582 1350272050 243475742 1439126377) := by
  rw [first_batched_horner,First07Word3,First07Slot3Spine,First07Slot3Horner0]
#print axioms First07Slot3Actual
end AspisRefine.PinnedArithmetic
