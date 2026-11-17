import AspisPinnedFirstGeometry11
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
theorem CirclePower3116 : (g^(3116:Nat)).val = (1527233907,798016497) := by
  exact circle_power_even 1558 156443817 945903105 1527233907 798016497 CirclePower1558 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-870258016171111536) 1527233907 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (295961384516703570) 798016497 2147483647).mpr (by norm_num))
theorem CirclePower3117 : (g^(3117:Nat)).val = (210398605,87399965) := by
  exact circle_power_odd 3116 1527233907 798016497 210398605 87399965 CirclePower3116 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1011894350090576217) 210398605 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1936550652158515455) 87399965 2147483647).mpr (by norm_num))
theorem CirclePower6234 : (g^(6234:Nat)).val = (138400719,368979999) := by
  exact circle_power_even 3117 210398605 87399965 138400719 368979999 CirclePower3117 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (36628819103944800) 138400719 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (36777661426097650) 368979999 2147483647).mpr (by norm_num))
theorem CirclePower6235 : (g^(6235:Nat)).val = (693262472,2129352067) := by
  exact circle_power_odd 6234 138400719 368979999 693262472 2129352067 CirclePower6234 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-467871000905726739) 693262472 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (175493748741660735) 2129352067 2147483647).mpr (by norm_num))
theorem CirclePower12470 : (g^(12470:Nat)).val = (1713994720,884144911) := by
  exact circle_power_even 6235 693262472 2129352067 1713994720 884144911 CirclePower6235 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-4053527370153621705) 1713994720 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2952399755453459248) 884144911 2147483647).mpr (by norm_num))
theorem CirclePower24940 : (g^(24940:Nat)).val = (1987468733,1768238345) := by
  exact circle_power_even 12470 1713994720 884144911 1987468733 1768238345 CirclePower12470 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2156065676540680479) 1987468733 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3030839418337739840) 1768238345 2147483647).mpr (by norm_num))
theorem CirclePower24941 : (g^(24941:Nat)).val = (1531978230,1226864524) := by
  exact circle_power_odd 24940 1987468733 1768238345 1531978230 1226864524 CirclePower24940 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2242147123367015469) 1531978230 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2520133854823306949) 1226864524 2147483647).mpr (by norm_num))
theorem CirclePower49882 : (g^(49882:Nat)).val = (1187706288,286102127) := by
  exact circle_power_even 24941 1531978230 1226864524 1187706288 286102127 CirclePower24941 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (841760736944186324) 1187706288 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3759059483854625040) 286102127 2147483647).mpr (by norm_num))
theorem CirclePower99764 : (g^(99764:Nat)).val = (425930515,1257945878) := by
  exact circle_power_even 49882 1187706288 286102127 425930515 1257945878 CirclePower49882 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1328791799480814815) 425930515 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (679610590496149152) 1257945878 2147483647).mpr (by norm_num))
theorem CirclePower99765 : (g^(99765:Nat)).val = (1561859802,1046989933) := by
  exact circle_power_odd 99764 425930515 1257945878 1561859802 1046989933 CirclePower99764 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1595090245146254564) 1561859802 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (540084931312370601) 1046989933 2147483647).mpr (by norm_num))
theorem CirclePower199530 : (g^(199530:Nat)).val = (1698590402,18954216) := by
  exact circle_power_even 99765 1561859802 1046989933 1698590402 18954216 CirclePower99765 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1343218121300134715) 1698590402 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3270502978902746532) 18954216 2147483647).mpr (by norm_num))
theorem CirclePower199531 : (g^(199531:Nat)).val = (91790343,1888588367) := by
  exact circle_power_odd 199530 1698590402 18954216 91790343 1888588367 CirclePower199530 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-24034166586514964) 91790343 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2153832712208231278) 1888588367 2147483647).mpr (by norm_num))
theorem CirclePower399062 : (g^(399062:Nat)).val = (1472777228,1542834977) := by
  exact circle_power_even 199531 91790343 1888588367 1472777228 1542834977 CirclePower199531 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3558340552899669040) 1472777228 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (346708347985479762) 1542834977 2147483647).mpr (by norm_num))
theorem CirclePower798124 : (g^(798124:Nat)).val = (858694110,712657029) := by
  exact circle_power_even 399062 1472777228 1542834977 858694110 712657029 CirclePower399062 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-211267002939226545) 858694110 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4544504441375007512) 712657029 2147483647).mpr (by norm_num))
theorem CirclePower798125 : (g^(798125:Nat)).val = (2003694804,361751763) := by
  exact circle_power_odd 798124 858694110 712657029 2003694804 361751763 CirclePower798124 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-903657536798665647) 2003694804 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1088834285245776588) 361751763 2147483647).mpr (by norm_num))
theorem CirclePower1596250 : (g^(1596250:Nat)).val = (1547125374,812633726) := by
  exact circle_power_even 798125 2003694804 361751763 1547125374 812633726 CirclePower798125 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3883928529542990247) 1547125374 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1449680255721878904) 812633726 2147483647).mpr (by norm_num))
theorem CirclePower3192500 : (g^(3192500:Nat)).val = (1806793448,1685505861) := by
  exact circle_power_even 1596250 1547125374 812633726 1806793448 1685505861 CirclePower1596250 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1733223350241996800) 1806793448 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2514492514525527048) 1685505861 2147483647).mpr (by norm_num))
theorem CirclePower6385000 : (g^(6385000:Nat)).val = (1960526756,833494950) := by
  exact circle_power_even 3192500 1806793448 1685505861 1960526756 833494950 CirclePower3192500 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (423572556270377383) 1960526756 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6090721892440797456) 833494950 2147483647).mpr (by norm_num))
theorem CirclePower12770000 : (g^(12770000:Nat)).val = (776750726,1013136995) := by
  exact circle_power_even 6385000 1960526756 833494950 776750726 1013136995 CirclePower6385000 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3148951329316381036) 776750726 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3268178300931764400) 1013136995 2147483647).mpr (by norm_num))
theorem CirclePower25540000 : (g^(25540000:Nat)).val = (1467554959,1216004320) := by
  exact circle_power_even 12770000 776750726 1013136995 1467554959 1216004320 CirclePower12770000 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-423104880296102949) 1467554959 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1573909792807416740) 1216004320 2147483647).mpr (by norm_num))
theorem CirclePower51080000 : (g^(51080000:Nat)).val = (1615420054,1243906269) := by
  exact circle_power_even 25540000 1467554959 1216004320 1615420054 1243906269 CirclePower25540000 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (675051051426829281) 1615420054 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3569106339962845760) 1243906269 2147483647).mpr (by norm_num))
theorem CirclePower102160000 : (g^(102160000:Nat)).val = (605029277,989340380) := by
  exact circle_power_even 51080000 1615420054 1243906269 605029277 989340380 CirclePower51080000 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1062279144807862555) 605029277 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4018862264477837052) 989340380 2147483647).mpr (by norm_num))
theorem CirclePower204320000 : (g^(204320000:Nat)).val = (1269572771,31866577) := by
  exact circle_power_even 102160000 605029277 989340380 1269572771 31866577 CirclePower102160000 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-612733961471401671) 1269572771 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1197159789636610520) 31866577 2147483647).mpr (by norm_num))
theorem CirclePower408640000 : (g^(408640000:Nat)).val = (1577436276,234206114) := by
  exact circle_power_even 204320000 1269572771 31866577 1577436276 234206114 CirclePower204320000 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1610799542134921512) 1577436276 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (80913876928349734) 234206114 2147483647).mpr (by norm_num))
theorem CirclePower817280000 : (g^(817280000:Nat)).val = (1890884281,1922104497) := by
  exact circle_power_even 408640000 1577436276 234206114 1890884281 1922104497 CirclePower408640000 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2433452701005767180) 1890884281 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (738890440569182928) 1922104497 2147483647).mpr (by norm_num))
theorem FirstGeometry12X : AspisWide.FinalEncoder.exactCircleX (K := WideExact) ⟨219971,by omega⟩ = (word 1890884281 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleX
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(817280000:Int)).val.1) = _
  rw [congrArg Prod.fst (first_circle_coordinates 817280000 1890884281 1922104497 CirclePower817280000)]
  rfl
#print axioms FirstGeometry12X
theorem FirstGeometry12Y : AspisWide.FinalEncoder.exactCircleY (K := WideExact) ⟨219971,by omega⟩ = (word 1922104497 0 0 0 0 0 0 0) := by
  unfold AspisWide.FinalEncoder.exactCircleY
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact ((g^(817280000:Int)).val.2) = _
  rw [congrArg Prod.snd (first_circle_coordinates 817280000 1890884281 1922104497 CirclePower817280000)]
  rfl
#print axioms FirstGeometry12Y
end AspisRefine.PinnedArithmetic
