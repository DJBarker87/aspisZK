import AspisPinnedFirstGeometry20
import AspisPinnedFirstGeometryCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
open AspisCircleGroupOrder
theorem CirclePower399 : (g^(399:Nat)).val = (410184019,1644661100) := by
  exact circle_power_odd 398 1915229291 1105504804 410184019 1644661100 CirclePower398 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1401793158024839110) 410184019 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2428533386954917101) 1644661100 2147483647).mpr (by norm_num))
theorem CirclePower798 : (g^(798:Nat)).val = (1853841185,313297504) := by
  exact circle_power_even 399 410184019 1644661100 1853841185 313297504 CirclePower399 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2536659204410217639) 1853841185 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1349227399781921800) 313297504 2147483647).mpr (by norm_num))
theorem CirclePower1596 : (g^(1596:Nat)).val = (49666306,1252828345) := by
  exact circle_power_even 798 1853841185 313297504 49666306 1252828345 CirclePower798 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3338571813189574209) 49666306 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1161607632145804480) 1252828345 2147483647).mpr (by norm_num))
theorem CirclePower1597 : (g^(1597:Nat)).val = (1019594850,1656701479) := by
  exact circle_power_odd 1596 49666306 1252828345 1019594850 1656701479 CirclePower1596 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1588601153550190323) 1019594850 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (62977465718392528) 1656701479 2147483647).mpr (by norm_num))
theorem CirclePower3194 : (g^(3194:Nat)).val = (554681847,1737887173) := by
  exact circle_power_even 1597 1019594850 1656701479 554681847 1737887173 CirclePower1597 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1705086132374264941) 554681847 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3378328591951566300) 1737887173 2147483647).mpr (by norm_num))
theorem CirclePower3195 : (g^(3195:Nat)).val = (755904736,1636963996) := by
  exact circle_power_odd 3194 554681847 1737887173 755904736 1636963996 CirclePower3194 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2203661481294682685) 755904736 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (703343143475251427) 1636963996 2147483647).mpr (by norm_num))
theorem CirclePower6390 : (g^(6390:Nat)).val = (1667334111,501377886) := by
  exact circle_power_even 3195 755904736 1636963996 1667334111 501377886 CirclePower3195 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2108259154293058320) 1667334111 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2474777674475770112) 501377886 2147483647).mpr (by norm_num))
theorem CirclePower6391 : (g^(6391:Nat)).val = (862225244,331016172) := by
  exact circle_power_odd 6390 1667334111 501377886 862225244 331016172 CirclePower6390 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-635753083904077956) 862225244 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2114199366641950125) 331016172 2147483647).mpr (by norm_num))
theorem CirclePower12782 : (g^(12782:Nat)).val = (1070817621,1072310009) := by
  exact circle_power_even 6391 862225244 331016172 1070817621 1072310009 CirclePower6391 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (633860665265325952) 1070817621 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (570820999341291936) 1072310009 2147483647).mpr (by norm_num))
theorem CirclePower25564 : (g^(25564:Nat)).val = (434499127,1866083043) := by
  exact circle_power_even 12782 1070817621 1072310009 434499127 1866083043 CirclePower12782 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3198377957480440) 434499127 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2296496905623737178) 1866083043 2147483647).mpr (by norm_num))
theorem CirclePower25565 : (g^(25565:Nat)).val = (1582131989,268280613) := by
  exact circle_power_odd 25564 434499127 1866083043 1582131989 268280613 CirclePower25564 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2366215360354819135) 1582131989 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (550950033851344607) 268280613 2147483647).mpr (by norm_num))
theorem CirclePower51130 : (g^(51130:Nat)).val = (298641318,231707034) := by
  exact circle_power_even 25565 1582131989 268280613 298641318 231707034 CirclePower25565 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2431167143305440352) 298641318 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (848910679711658514) 231707034 2147483647).mpr (by norm_num))
theorem CirclePower51131 : (g^(51131:Nat)).val = (2065270203,1741892838) := by
  exact circle_power_odd 51130 298641318 231707034 2065270203 1741892838 CirclePower51130 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-293807257986980346) 2065270203 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (378680722523716782) 1741892838 2147483647).mpr (by norm_num))
theorem CirclePower102262 : (g^(102262:Nat)).val = (428462439,734647743) := by
  exact circle_power_even 51131 2065270203 1741892838 428462439 734647743 CirclePower51131 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1231150352323966965) 428462439 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7194958750281012228) 734647743 2147483647).mpr (by norm_num))
theorem CirclePower204524 : (g^(204524:Nat)).val = (1564443456,1901265027) := by
  exact circle_power_even 102262 428462439 734647743 1564443456 1901265027 CirclePower102262 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-356127244661165328) 1564443456 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (629537927543250354) 1901265027 2147483647).mpr (by norm_num))
theorem CirclePower204525 : (g^(204525:Nat)).val = (326205833,1894522552) := by
  exact circle_power_odd 204524 1564443456 1901265027 326205833 1894522552 CirclePower204524 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2410826529763527309) 326205833 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1983732802425510342) 1894522552 2147483647).mpr (by norm_num))
theorem CirclePower409050 : (g^(409050:Nat)).val = (1793254616,1684844418) := by
  exact circle_power_even 204525 326205833 1894522552 1793254616 1684844418 CirclePower204525 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3482805454553368815) 1793254616 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1236008614424891632) 1684844418 2147483647).mpr (by norm_num))
theorem CirclePower818100 : (g^(818100:Nat)).val = (644196079,1095222514) := by
  exact circle_power_even 409050 1793254616 1684844418 644196079 1095222514 CirclePower409050 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (377061404939548732) 644196079 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6042710059640666976) 1095222514 2147483647).mpr (by norm_num))
theorem CirclePower818101 : (g^(818101:Nat)).val = (592444578,573618963) := by
  exact circle_power_odd 818100 644196079 1095222514 592444578 573618963 CirclePower818100 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1388755095279390864) 592444578 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (816848246692687045) 573618963 2147483647).mpr (by norm_num))
theorem CirclePower1636202 : (g^(1636202:Nat)).val = (1980927311,1888587127) := by
  exact circle_power_even 818101 592444578 573618963 1980927311 1888587127 CirclePower818101 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (21951863288402715) 1980927311 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (679674888934665228) 1888587127 2147483647).mpr (by norm_num))
theorem CirclePower3272404 : (g^(3272404:Nat)).val = (1544334134,940794818) := by
  exact circle_power_even 1636202 1980927311 1888587127 1544334134 940794818 CirclePower1636202 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (357311675195576592) 1544334134 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7482307638154650994) 940794818 2147483647).mpr (by norm_num))
theorem CirclePower6544808 : (g^(6544808:Nat)).val = (596036997,709507813) := by
  exact circle_power_even 3272404 1544334134 940794818 596036997 709507813 CirclePower3272404 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1499873027861876832) 596036997 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2905803101055435224) 709507813 2147483647).mpr (by norm_num))
theorem CirclePower13089616 : (g^(13089616:Nat)).val = (1747786473,816422752) := by
  exact circle_power_even 6544808 596036997 709507813 1747786473 816422752 CirclePower6544808 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-148141234915264960) 1747786473 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (845785812417115122) 816422752 2147483647).mpr (by norm_num))
theorem CirclePower26179232 : (g^(26179232:Nat)).val = (990840673,1612286838) := by
  exact circle_power_even 13089616 1747786473 816422752 990840673 1612286838 CirclePower13089616 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2388211445218526225) 990840673 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2853865284390067392) 1612286838 2147483647).mpr (by norm_num))
theorem CirclePower52358464 : (g^(52358464:Nat)).val = (1571331747,1300119822) := by
  exact circle_power_even 26179232 990840673 1612286838 1571331747 1300119822 CirclePower26179232 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1617703608716945315) 1571331747 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3195038751265923948) 1300119822 2147483647).mpr (by norm_num))
theorem CirclePower104716928 : (g^(104716928:Nat)).val = (361431262,115065309) := by
  exact circle_power_even 52358464 1571331747 1300119822 361431262 115065309 CirclePower52358464 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (778771907572760325) 361431262 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4085839102425178068) 115065309 2147483647).mpr (by norm_num))
theorem CirclePower209433856 : (g^(209433856:Nat)).val = (1097459584,795950153) := by
  exact circle_power_even 104716928 361431262 115065309 1097459584 795950153 CirclePower104716928 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (117392531815647163) 1097459584 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (83176399688579916) 795950153 2147483647).mpr (by norm_num))
theorem CirclePower418867712 : (g^(418867712:Nat)).val = (864832890,40339869) := by
  exact circle_power_even 209433856 1097459584 795950153 864832890 40339869 CirclePower209433856 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (570880892452729647) 864832890 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1747046247592232704) 40339869 2147483647).mpr (by norm_num))
theorem CirclePower837735424 : (g^(837735424:Nat)).val = (189401941,656368307) := by
  exact circle_power_even 418867712 864832890 40339869 189401941 656368307 CirclePower418867712 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (746308622594814939) 189401941 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (69774490978982820) 656368307 2147483647).mpr (by norm_num))
theorem FirstGeometry21X : AspisWide.FinalEncoder.exactCircleX (K := WideExact) ⟨187875,by omega⟩ = (word 189401941 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleX
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(837735424:Int)).val.1) = _
  rw [congrArg Prod.fst (first_circle_coordinates 837735424 189401941 656368307 CirclePower837735424)]
  rfl
#print axioms FirstGeometry21X
theorem FirstGeometry21Y : AspisWide.FinalEncoder.exactCircleY (K := WideExact) ⟨187875,by omega⟩ = (word 656368307 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleY
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(837735424:Int)).val.2) = _
  rw [congrArg Prod.snd (first_circle_coordinates 837735424 189401941 656368307 CirclePower837735424)]
  rfl
#print axioms FirstGeometry21Y
end AspisRefine.PinnedArithmetic
