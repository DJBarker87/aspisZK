import AspisPinnedFirst21Slot0
import AspisPinnedFirst21Slot1
import AspisPinnedFirst21Slot2
import AspisPinnedFirst21Slot3
import AspisPinnedFirstGeometry21
import AspisPinnedSecondValue21
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
open AspisV5FriConcreteEncoderCommutation
def First21FoldCoefficients : Fin 4 → WideExact := ![(word 1476808248 404434122 929803361 1424362642 422799815 832592185 813710263 338686881),(word 728235144 1297648950 605118240 940530802 363166750 77413317 2060361769 639552812),(word 7219663 208457004 1461549616 2066748239 1008245264 1932235347 1863505504 1795853727),(word 2049286588 80856690 355733908 954018539 927139302 519775937 1312586595 1628803337)]
def First21FoldFibre : Fin 4 → WideExact := ![(word 1523242871 221357409 851553822 1754670509 2070078 1553134994 77994217 1928243903),(word 197181715 612880047 1900464390 976378021 867478913 243058154 6338705 1332517271),(word 537914876 1063245095 1621410554 91641561 1170220780 2090299223 1577860724 1154825062),(word 1501409883 1867737584 1493268325 727276830 1798913136 1591360016 1592647406 1234128582)]
theorem First21FoldWords : FirstFold.fibre
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    ⟨187875,by omega⟩ = First21FoldFibre := by
  funext t
  fin_cases t
  · exact First21Slot0Actual
  · exact First21Slot1Actual
  · exact First21Slot2Actual
  · exact First21Slot3Actual
theorem First21FoldPlus0 : (word 1476808248 404434122 929803361 1424362642 422799815 832592185 813710263 338686881) + (word 189401941 0 0 0 0 0 0 0) * (word 7219663 208457004 1461549616 2066748239 1008245264 1932235347 1863505504 1795853727) = (word 860212293 417118728 1376009106 1365524265 1508516319 898096574 42166461 1630380587) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1367419662374131) 860212293 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (39482161577078886) 417118728 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (276820335068008017) 1376009106 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (391446129449294541) 1365524265 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (190963610428457239) 1508516319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (365969126023200712) 898096574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (352951560335493527) 42166461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (340138181984570988) 1630380587 2147483647).mpr (by norm_num)
theorem First21FoldProduct0 : (word 0 0 0 0 0 0 0 0) + (word 189401941 0 0 0 0 0 0 0) * (word 7219663 208457004 1461549616 2066748239 1008245264 1932235347 1863505504 1795853727) = (word 1530887692 12684606 446205745 2088645270 1085716504 65504389 1375939845 1291693706) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1367418185565883) 1530887692 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (39482161172644764) 12684606 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (276820334138204656) 446205745 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (391446128024931899) 2088645270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (190963610005657424) 1085716504 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (365969125190608527) 65504389 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (352951559521783264) 1375939845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (340138181645884107) 1291693706 2147483647).mpr (by norm_num)
theorem First21FoldMinus0 : (word 1476808248 404434122 929803361 1424362642 422799815 832592185 813710263 338686881) - (word 1530887692 12684606 446205745 2088645270 1085716504 65504389 1375939845 1291693706) = (word 2093404203 391749516 483597616 1483201019 1484566958 767087796 1585254065 1194476822) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-54079444) 2093404203 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (391749516) 391749516 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (483597616) 483597616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-664282628) 1483201019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-662916689) 1484566958 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (767087796) 767087796 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-562229582) 1585254065 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-953006825) 1194476822 2147483647).mpr (by norm_num)
theorem First21FoldPlus1 : (word 728235144 1297648950 605118240 940530802 363166750 77413317 2060361769 639552812) + (word 189401941 0 0 0 0 0 0 0) * (word 2049286588 80856690 355733908 954018539 927139302 519775937 1312586595 1628803337) = (word 922200172 770123730 1573080769 541629455 1803750817 439412255 11881864 665672624) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (388138858160702452) 922200172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15314415326484240) 770123730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (67376693259833668) 1573080769 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (180692963977115001) 541629455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (175601983739351932) 1803750817 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (98446571430307034) 439412255 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (248606450883942664) 11881864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (308498514174629929) 665672624 2147483647).mpr (by norm_num)
theorem First21FoldProduct1 : (word 0 0 0 0 0 0 0 0) + (word 189401941 0 0 0 0 0 0 0) * (word 2049286588 80856690 355733908 954018539 927139302 519775937 1312586595 1628803337) = (word 193965028 1619958427 967962529 1748582300 1440584067 361998938 99003742 26119812) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (388138857432467308) 193965028 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15314414028835290) 1619958427 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (67376692654715428) 967962529 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (180692963036584199) 1748582300 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (175601983376185182) 1440584067 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (98446571352893717) 361998938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (248606448823580895) 99003742 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (308498513535077117) 26119812 2147483647).mpr (by norm_num)
theorem First21FoldMinus1 : (word 728235144 1297648950 605118240 940530802 363166750 77413317 2060361769 639552812) - (word 193965028 1619958427 967962529 1748582300 1440584067 361998938 99003742 26119812) = (word 534270116 1825174170 1784639358 1339432149 1070066330 1862898026 1961358027 613433000) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (534270116) 534270116 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-322309477) 1825174170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-362844289) 1784639358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-808051498) 1339432149 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1077417317) 1070066330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-284585621) 1862898026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1961358027) 1961358027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (613433000) 613433000 2147483647).mpr (by norm_num)
theorem First21FoldEvaluation0 : (word 860212293 417118728 1376009106 1365524265 1508516319 898096574 42166461 1630380587) + (word 656368307 0 0 0 0 0 0 0) * (word 922200172 770123730 1573080769 541629455 1803750817 439412255 11881864 665672624) = (word 1523242871 221357409 851553822 1754670509 2070078 1553134994 77994217 1928243903) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (605302966470961097) 1523242871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (505484809257743838) 221357409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1032520362498797189) 851553822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (355508409765206950) 1754670509 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1183924871512673138) 2070078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (288416278787498859) 1553134994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7798878999850709) 77994217 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (436926414861508155) 1928243903 2147483647).mpr (by norm_num)
theorem First21FoldEvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 656368307 0 0 0 0 0 0 0) * (word 922200172 770123730 1573080769 541629455 1803750817 439412255 11881864 665672624) = (word 663030578 1951722328 1623028363 389146244 641037406 655038420 35827756 297863316) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (605302965610748804) 663030578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (505484808840625110) 1951722328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1032520361122788083) 1623028363 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (355508408399682685) 389146244 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1183924870004156819) 641037406 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (288416277889402285) 655038420 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7798878957684248) 35827756 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (436926413231127568) 297863316 2147483647).mpr (by norm_num)
theorem First21FoldEvaluation1 : (word 860212293 417118728 1376009106 1365524265 1508516319 898096574 42166461 1630380587) - (word 663030578 1951722328 1623028363 389146244 641037406 655038420 35827756 297863316) = (word 197181715 612880047 1900464390 976378021 867478913 243058154 6338705 1332517271) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (197181715) 197181715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1534603600) 612880047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-247019257) 1900464390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (976378021) 976378021 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (867478913) 867478913 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (243058154) 243058154 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6338705) 6338705 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1332517271) 1332517271 2147483647).mpr (by norm_num)
theorem First21FoldEvaluation2 : (word 2093404203 391749516 483597616 1483201019 1484566958 767087796 1585254065 1194476822) + (word 1491115340 0 0 0 0 0 0 0) * (word 534270116 1825174170 1784639358 1339432149 1070066330 1862898026 1961358027 613433000) = (word 537914876 1063245095 1621410554 91641561 1170220780 2090299223 1577860724 1154825062) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (796658367764583643) 537914876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2721545203450517316) 1063245095 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2661103123565149336) 1621410554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1997247825746266679) 91641561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1595592320965069158) 1170220780 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2777795824191406636) 2090299223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2924611042877088245) 1577860724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (914699357556696822) 1154825062 2147483647).mpr (by norm_num)
theorem First21FoldEvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 1491115340 0 0 0 0 0 0 0) * (word 534270116 1825174170 1784639358 1339432149 1070066330 1862898026 1961358027 613433000) = (word 591994320 671495579 1137812938 755924189 1833137469 1323211427 2140090306 2107831887) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (796658365671179440) 591994320 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2721545203058767800) 671495579 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2661103123081551720) 1137812938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1997247824263065660) 755924189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1595592319480502200) 1833137469 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2777795823424318840) 1323211427 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2924611041291834180) 2140090306 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (914699356362220000) 2107831887 2147483647).mpr (by norm_num)
theorem First21FoldEvaluation3 : (word 2093404203 391749516 483597616 1483201019 1484566958 767087796 1585254065 1194476822) - (word 591994320 671495579 1137812938 755924189 1833137469 1323211427 2140090306 2107831887) = (word 1501409883 1867737584 1493268325 727276830 1798913136 1591360016 1592647406 1234128582) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1501409883) 1501409883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-279746063) 1867737584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-654215322) 1493268325 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (727276830) 727276830 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-348570511) 1798913136 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-556123631) 1591360016 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-554836241) 1592647406 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-913355065) 1234128582 2147483647).mpr (by norm_num)
theorem First21FoldNegY : -(word 656368307 0 0 0 0 0 0 0) = (word 1491115340 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  exact (ZMod.intCast_eq_intCast_iff' (-656368307) 1491115340 2147483647).mpr (by norm_num)
theorem First21FoldEvaluation : FirstFold.fibreEvaluate ⟨187875,by omega⟩ First21FoldCoefficients = First21FoldFibre := by
  unfold FirstFold.fibreEvaluate
  rw [FirstGeometry21X,FirstGeometry21Y,First21FoldNegY]
  unfold First21FoldCoefficients
  rw [radix4_evaluate_normalized,First21FoldPlus0,First21FoldPlus1]
  have p0 : (word 189401941 0 0 0 0 0 0 0) * (word 7219663 208457004 1461549616 2066748239 1008245264 1932235347 1863505504 1795853727) = (word 1530887692 12684606 446205745 2088645270 1085716504 65504389 1375939845 1291693706) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First21FoldProduct0
  have p1 : (word 189401941 0 0 0 0 0 0 0) * (word 2049286588 80856690 355733908 954018539 927139302 519775937 1312586595 1628803337) = (word 193965028 1619958427 967962529 1748582300 1440584067 361998938 99003742 26119812) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First21FoldProduct1
  rw [p0,p1,First21FoldMinus0,First21FoldMinus1]
  have ep1 : (word 656368307 0 0 0 0 0 0 0) * (word 922200172 770123730 1573080769 541629455 1803750817 439412255 11881864 665672624) = (word 663030578 1951722328 1623028363 389146244 641037406 655038420 35827756 297863316) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First21FoldEvalProduct1
  have ep3 : (word 1491115340 0 0 0 0 0 0 0) * (word 534270116 1825174170 1784639358 1339432149 1070066330 1862898026 1961358027 613433000) = (word 591994320 671495579 1137812938 755924189 1833137469 1323211427 2140090306 2107831887) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First21FoldEvalProduct3
  rw [First21FoldEvaluation0,First21FoldEvaluation2,ep1,ep3,First21FoldEvaluation1,First21FoldEvaluation3]
  rfl
theorem First21FoldHornerCell3 : (word 2049286588 80856690 355733908 954018539 927139302 519775937 1312586595 1628803337) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 0 0 0 0 0 0 0 0) = (word 2049286588 80856690 355733908 954018539 927139302 519775937 1312586595 1628803337) := by
  exact horner_zero_cell _ _
theorem First21FoldHornerCell2 : (word 7219663 208457004 1461549616 2066748239 1008245264 1932235347 1863505504 1795853727) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 2049286588 80856690 355733908 954018539 927139302 519775937 1312586595 1628803337) = (word 1583291234 1317705287 1843250515 1052306333 1968723665 433102221 1813426432 1078465748) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11409046421928066575) 1583291234 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13231605857483644780) 1317705287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4912109014475315308) 1843250515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8400513661517409862) 1052306333 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4028891637216487931) 1968723665 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13669010015924286762) 433102221 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (842538169599793408) 1813426432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9729764813792997818) 1078465748 2147483647).mpr (by norm_num)
theorem First21FoldHornerCell1 : (word 728235144 1297648950 605118240 940530802 363166750 77413317 2060361769 639552812) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1583291234 1317705287 1843250515 1052306333 1968723665 433102221 1813426432 1078465748) = (word 679701776 320001650 944624501 1027822205 203992802 1300145376 1857672850 1689436144) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7921768303509177940) 679701776 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26892626850558196518) 320001650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2381316504652736269) 944624501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15424598807989777585) 1027822205 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4933839276437030848) 203992802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20076543996825057298) 1300145376 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2329994948974099059) 1857672850 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12438447687109854052) 1689436144 2147483647).mpr (by norm_num)
theorem First21FoldHornerCell0 : (word 1476808248 404434122 929803361 1424362642 422799815 832592185 813710263 338686881) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 679701776 320001650 944624501 1027822205 203992802 1300145376 1857672850 1689436144) = (word 52412469 270938729 25966741 554955309 1069254273 1436649735 1077473187 1476203056) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-14549250355319643022) 52412469 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14066902692185692022) 270938729 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-9876502911453954373) 25966741 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9063356556208565410) 554955309 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7075730961054327257) 1069254273 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16118993319307850489) 1436649735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-650844926597564502) 1077473187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9427535898516547144) 1476203056 2147483647).mpr (by norm_num)
def First21FoldTail4 : List WideExact := []
theorem First21FoldHorner4 : horner Opening0Point First21FoldTail4 = (word 0 0 0 0 0 0 0 0) := by rfl
def First21FoldTail3 : List WideExact := (word 2049286588 80856690 355733908 954018539 927139302 519775937 1312586595 1628803337) :: First21FoldTail4
theorem First21FoldHorner3 : horner Opening0Point First21FoldTail3 = (word 2049286588 80856690 355733908 954018539 927139302 519775937 1312586595 1628803337) := by
  rw [First21FoldTail3]
  exact horner_step _ _ _ _ _ First21FoldHorner4 First21FoldHornerCell3
def First21FoldTail2 : List WideExact := (word 7219663 208457004 1461549616 2066748239 1008245264 1932235347 1863505504 1795853727) :: First21FoldTail3
theorem First21FoldHorner2 : horner Opening0Point First21FoldTail2 = (word 1583291234 1317705287 1843250515 1052306333 1968723665 433102221 1813426432 1078465748) := by
  rw [First21FoldTail2]
  exact horner_step _ _ _ _ _ First21FoldHorner3 First21FoldHornerCell2
def First21FoldTail1 : List WideExact := (word 728235144 1297648950 605118240 940530802 363166750 77413317 2060361769 639552812) :: First21FoldTail2
theorem First21FoldHorner1 : horner Opening0Point First21FoldTail1 = (word 679701776 320001650 944624501 1027822205 203992802 1300145376 1857672850 1689436144) := by
  rw [First21FoldTail1]
  exact horner_step _ _ _ _ _ First21FoldHorner2 First21FoldHornerCell1
def First21FoldTail0 : List WideExact := (word 1476808248 404434122 929803361 1424362642 422799815 832592185 813710263 338686881) :: First21FoldTail1
theorem First21FoldHorner0 : horner Opening0Point First21FoldTail0 = (word 52412469 270938729 25966741 554955309 1069254273 1436649735 1077473187 1476203056) := by
  rw [First21FoldTail0]
  exact horner_step _ _ _ _ _ First21FoldHorner1 First21FoldHornerCell0
theorem First21FoldSpine : List.ofFn First21FoldCoefficients = First21FoldTail0 := by rfl
attribute [local irreducible] word Opening0Point PinnedGamma
theorem First21FoldActual : FirstFold.foldWord Opening0Point
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    (pinnedQueries ⟨21,by omega⟩) = (words pinnedParsed pinnedQueries).final (pinnedQueries ⟨21,by omega⟩) := by
  have hc := first_channels _ (⟨187875,by omega⟩ : Fin 262144) First21FoldCoefficients (First21FoldWords.trans First21FoldEvaluation.symm)
  change FirstFold.foldWord Opening0Point _ (⟨187875,by omega⟩ : Fin 262144) = _
  rw [first_curve_horner _ _ _ _ hc,First21FoldSpine,First21FoldHorner0]
  have hv := congrFun Second21Fibre (3 : Fin 4)
  exact hv.symm
#print axioms First21FoldWords
#print axioms First21FoldEvaluation
#print axioms First21FoldActual
end AspisRefine.PinnedArithmetic
