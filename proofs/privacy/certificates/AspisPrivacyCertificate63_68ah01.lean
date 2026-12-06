import AspisPrivacyCertificate63_68ah00

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Semantic
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Binary cell 2/123; source exponent prefix 7. -/
theorem fallbackPower_false_step00268 : qpow4 (limbs68 3 1 0 0) 7 = limbs68 2147481655 2456 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*3+1) = limbs68 2147481655 2456 0 0
  rw [qpow4_odd68,fallbackPower_false_step00168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 3/123; source exponent prefix 15. -/
theorem fallbackPower_false_step00368 : qpow4 (limbs68 3 1 0 0) 15 = limbs68 3593088 2116065663 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*7+1) = limbs68 3593088 2116065663 0 0
  rw [qpow4_odd68,fallbackPower_false_step00268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 4/123; source exponent prefix 31. -/
theorem fallbackPower_false_step00468 : qpow4 (limbs68 3 1 0 0) 31 = limbs68 1717589661 193840110 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*15+1) = limbs68 1717589661 193840110 0 0
  rw [qpow4_odd68,fallbackPower_false_step00368]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 5/123; source exponent prefix 63. -/
theorem fallbackPower_false_step00568 : qpow4 (limbs68 3 1 0 0) 63 = limbs68 1288387118 1799941706 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*31+1) = limbs68 1288387118 1799941706 0 0
  rw [qpow4_odd68,fallbackPower_false_step00468]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 6/123; source exponent prefix 127. -/
theorem fallbackPower_false_step00668 : qpow4 (limbs68 3 1 0 0) 127 = limbs68 610968994 263784947 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*63+1) = limbs68 610968994 263784947 0 0
  rw [qpow4_odd68,fallbackPower_false_step00568]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 7/123; source exponent prefix 255. -/
theorem fallbackPower_false_step00768 : qpow4 (limbs68 3 1 0 0) 255 = limbs68 1799577562 1941800183 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*127+1) = limbs68 1799577562 1941800183 0 0
  rw [qpow4_odd68,fallbackPower_false_step00668]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 8/123; source exponent prefix 511. -/
theorem fallbackPower_false_step00868 : qpow4 (limbs68 3 1 0 0) 511 = limbs68 1336185295 1336176046 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*255+1) = limbs68 1336185295 1336176046 0 0
  rw [qpow4_odd68,fallbackPower_false_step00768]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 9/123; source exponent prefix 1023. -/
theorem fallbackPower_false_step00968 : qpow4 (limbs68 3 1 0 0) 1023 = limbs68 114283173 1727228106 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*511+1) = limbs68 114283173 1727228106 0 0
  rw [qpow4_odd68,fallbackPower_false_step00868]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_false_step00268
#print axioms fallbackPower_false_step00368
#print axioms fallbackPower_false_step00468
#print axioms fallbackPower_false_step00568
#print axioms fallbackPower_false_step00668
#print axioms fallbackPower_false_step00768
#print axioms fallbackPower_false_step00868
#print axioms fallbackPower_false_step00968
/-- Binary cell 2/123; source exponent prefix 7. -/
theorem fallbackPower_true_step00268 : qpow4 (limbs68 4 1 2 0) 7 = limbs68 2147435183 458359 38882 305768 := by
  change qpow4 (limbs68 4 1 2 0) (2*3+1) = limbs68 2147435183 458359 38882 305768
  rw [qpow4_odd68,fallbackPower_true_step00168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 3/123; source exponent prefix 15. -/
theorem fallbackPower_true_step00368 : qpow4 (limbs68 4 1 2 0) 15 = limbs68 1618122572 1384443730 271035067 331083260 := by
  change qpow4 (limbs68 4 1 2 0) (2*7+1) = limbs68 1618122572 1384443730 271035067 331083260
  rw [qpow4_odd68,fallbackPower_true_step00268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 4/123; source exponent prefix 31. -/
theorem fallbackPower_true_step00468 : qpow4 (limbs68 4 1 2 0) 31 = limbs68 1537567244 894284334 1615872645 654553480 := by
  change qpow4 (limbs68 4 1 2 0) (2*15+1) = limbs68 1537567244 894284334 1615872645 654553480
  rw [qpow4_odd68,fallbackPower_true_step00368]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 5/123; source exponent prefix 63. -/
theorem fallbackPower_true_step00568 : qpow4 (limbs68 4 1 2 0) 63 = limbs68 233857221 1814077369 1418647772 2090237285 := by
  change qpow4 (limbs68 4 1 2 0) (2*31+1) = limbs68 233857221 1814077369 1418647772 2090237285
  rw [qpow4_odd68,fallbackPower_true_step00468]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 6/123; source exponent prefix 127. -/
theorem fallbackPower_true_step00668 : qpow4 (limbs68 4 1 2 0) 127 = limbs68 1626364765 1578227172 1890637550 1032364068 := by
  change qpow4 (limbs68 4 1 2 0) (2*63+1) = limbs68 1626364765 1578227172 1890637550 1032364068
  rw [qpow4_odd68,fallbackPower_true_step00568]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 7/123; source exponent prefix 255. -/
theorem fallbackPower_true_step00768 : qpow4 (limbs68 4 1 2 0) 255 = limbs68 1138475745 1883231825 667886862 844432143 := by
  change qpow4 (limbs68 4 1 2 0) (2*127+1) = limbs68 1138475745 1883231825 667886862 844432143
  rw [qpow4_odd68,fallbackPower_true_step00668]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 8/123; source exponent prefix 511. -/
theorem fallbackPower_true_step00868 : qpow4 (limbs68 4 1 2 0) 511 = limbs68 924427166 2031229481 1118451216 381299476 := by
  change qpow4 (limbs68 4 1 2 0) (2*255+1) = limbs68 924427166 2031229481 1118451216 381299476
  rw [qpow4_odd68,fallbackPower_true_step00768]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 9/123; source exponent prefix 1023. -/
theorem fallbackPower_true_step00968 : qpow4 (limbs68 4 1 2 0) 1023 = limbs68 1865825128 1180297933 240222058 2044631402 := by
  change qpow4 (limbs68 4 1 2 0) (2*511+1) = limbs68 1865825128 1180297933 240222058 2044631402
  rw [qpow4_odd68,fallbackPower_true_step00868]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_true_step00268
#print axioms fallbackPower_true_step00368
#print axioms fallbackPower_true_step00468
#print axioms fallbackPower_true_step00568
#print axioms fallbackPower_true_step00668
#print axioms fallbackPower_true_step00768
#print axioms fallbackPower_true_step00868
#print axioms fallbackPower_true_step00968
end PTOP.AspisPrivacyCertificate62
