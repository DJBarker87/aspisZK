import AspisPrivacyCertificate63_68ah06

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Semantic
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Binary cell 50/123; source exponent prefix 2251799809490944. -/
theorem fallbackPower_false_step05068 : qpow4 (limbs68 3 1 0 0) 2251799809490944 = limbs68 271477614 1217644634 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*1125899904745472) = limbs68 271477614 1217644634 0 0
  rw [qpow4_even68,fallbackPower_false_step04968]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 51/123; source exponent prefix 4503599618981888. -/
theorem fallbackPower_false_step05168 : qpow4 (limbs68 3 1 0 0) 4503599618981888 = limbs68 223945548 992804730 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*2251799809490944) = limbs68 223945548 992804730 0 0
  rw [qpow4_even68,fallbackPower_false_step05068]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 52/123; source exponent prefix 9007199237963776. -/
theorem fallbackPower_false_step05268 : qpow4 (limbs68 3 1 0 0) 9007199237963776 = limbs68 551183956 62823307 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*4503599618981888) = limbs68 551183956 62823307 0 0
  rw [qpow4_even68,fallbackPower_false_step05168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 53/123; source exponent prefix 18014398475927552. -/
theorem fallbackPower_false_step05368 : qpow4 (limbs68 3 1 0 0) 18014398475927552 = limbs68 1970539204 61926460 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*9007199237963776) = limbs68 1970539204 61926460 0 0
  rw [qpow4_even68,fallbackPower_false_step05268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 54/123; source exponent prefix 36028796951855104. -/
theorem fallbackPower_false_step05468 : qpow4 (limbs68 3 1 0 0) 36028796951855104 = limbs68 1094747460 1854180616 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*18014398475927552) = limbs68 1094747460 1854180616 0 0
  rw [qpow4_even68,fallbackPower_false_step05368]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 55/123; source exponent prefix 72057593903710208. -/
theorem fallbackPower_false_step05568 : qpow4 (limbs68 3 1 0 0) 72057593903710208 = limbs68 323302917 1973634602 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*36028796951855104) = limbs68 323302917 1973634602 0 0
  rw [qpow4_even68,fallbackPower_false_step05468]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 56/123; source exponent prefix 144115187807420416. -/
theorem fallbackPower_false_step05668 : qpow4 (limbs68 3 1 0 0) 144115187807420416 = limbs68 774537760 738862539 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*72057593903710208) = limbs68 774537760 738862539 0 0
  rw [qpow4_even68,fallbackPower_false_step05568]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 57/123; source exponent prefix 288230375614840832. -/
theorem fallbackPower_false_step05768 : qpow4 (limbs68 3 1 0 0) 288230375614840832 = limbs68 884200930 1263282717 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*144115187807420416) = limbs68 884200930 1263282717 0 0
  rw [qpow4_even68,fallbackPower_false_step05668]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_false_step05068
#print axioms fallbackPower_false_step05168
#print axioms fallbackPower_false_step05268
#print axioms fallbackPower_false_step05368
#print axioms fallbackPower_false_step05468
#print axioms fallbackPower_false_step05568
#print axioms fallbackPower_false_step05668
#print axioms fallbackPower_false_step05768
/-- Binary cell 50/123; source exponent prefix 2251799809490944. -/
theorem fallbackPower_true_step05068 : qpow4 (limbs68 4 1 2 0) 2251799809490944 = limbs68 2056863331 1786920650 28679596 2001396868 := by
  change qpow4 (limbs68 4 1 2 0) (2*1125899904745472) = limbs68 2056863331 1786920650 28679596 2001396868
  rw [qpow4_even68,fallbackPower_true_step04968]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 51/123; source exponent prefix 4503599618981888. -/
theorem fallbackPower_true_step05168 : qpow4 (limbs68 4 1 2 0) 4503599618981888 = limbs68 1690728444 621576024 4075386 627933235 := by
  change qpow4 (limbs68 4 1 2 0) (2*2251799809490944) = limbs68 1690728444 621576024 4075386 627933235
  rw [qpow4_even68,fallbackPower_true_step05068]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 52/123; source exponent prefix 9007199237963776. -/
theorem fallbackPower_true_step05268 : qpow4 (limbs68 4 1 2 0) 9007199237963776 = limbs68 57637512 1297805223 1388147975 1946593054 := by
  change qpow4 (limbs68 4 1 2 0) (2*4503599618981888) = limbs68 57637512 1297805223 1388147975 1946593054
  rw [qpow4_even68,fallbackPower_true_step05168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 53/123; source exponent prefix 18014398475927552. -/
theorem fallbackPower_true_step05368 : qpow4 (limbs68 4 1 2 0) 18014398475927552 = limbs68 1476925751 1887235947 1095571940 1530385297 := by
  change qpow4 (limbs68 4 1 2 0) (2*9007199237963776) = limbs68 1476925751 1887235947 1095571940 1530385297
  rw [qpow4_even68,fallbackPower_true_step05268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 54/123; source exponent prefix 36028796951855104. -/
theorem fallbackPower_true_step05468 : qpow4 (limbs68 4 1 2 0) 36028796951855104 = limbs68 1255740192 1021988880 1673695763 340347828 := by
  change qpow4 (limbs68 4 1 2 0) (2*18014398475927552) = limbs68 1255740192 1021988880 1673695763 340347828
  rw [qpow4_even68,fallbackPower_true_step05368]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 55/123; source exponent prefix 72057593903710208. -/
theorem fallbackPower_true_step05568 : qpow4 (limbs68 4 1 2 0) 72057593903710208 = limbs68 2009648345 2043341002 911981143 1472133793 := by
  change qpow4 (limbs68 4 1 2 0) (2*36028796951855104) = limbs68 2009648345 2043341002 911981143 1472133793
  rw [qpow4_even68,fallbackPower_true_step05468]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 56/123; source exponent prefix 144115187807420416. -/
theorem fallbackPower_true_step05668 : qpow4 (limbs68 4 1 2 0) 144115187807420416 = limbs68 165514751 144639155 1232277693 1346201973 := by
  change qpow4 (limbs68 4 1 2 0) (2*72057593903710208) = limbs68 165514751 144639155 1232277693 1346201973
  rw [qpow4_even68,fallbackPower_true_step05568]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 57/123; source exponent prefix 288230375614840832. -/
theorem fallbackPower_true_step05768 : qpow4 (limbs68 4 1 2 0) 288230375614840832 = limbs68 1657646179 1174916498 1409142761 1325241257 := by
  change qpow4 (limbs68 4 1 2 0) (2*144115187807420416) = limbs68 1657646179 1174916498 1409142761 1325241257
  rw [qpow4_even68,fallbackPower_true_step05668]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_true_step05068
#print axioms fallbackPower_true_step05168
#print axioms fallbackPower_true_step05268
#print axioms fallbackPower_true_step05368
#print axioms fallbackPower_true_step05468
#print axioms fallbackPower_true_step05568
#print axioms fallbackPower_true_step05668
#print axioms fallbackPower_true_step05768
end PTOP.AspisPrivacyCertificate62
