import AspisPrivacyCertificate63_68ah07

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Semantic
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Binary cell 58/123; source exponent prefix 576460751229681664. -/
theorem fallbackPower_false_step05868 : qpow4 (limbs68 3 1 0 0) 576460751229681664 = limbs68 0 454956053 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*288230375614840832) = limbs68 0 454956053 0 0
  rw [qpow4_even68,fallbackPower_false_step05768]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 59/123; source exponent prefix 1152921502459363329. -/
theorem fallbackPower_false_step05968 : qpow4 (limbs68 3 1 0 0) 1152921502459363329 = limbs68 21363766 1438777020 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*576460751229681664+1) = limbs68 21363766 1438777020 0 0
  rw [qpow4_odd68,fallbackPower_false_step05868]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 60/123; source exponent prefix 2305843004918726658. -/
theorem fallbackPower_false_step06068 : qpow4 (limbs68 3 1 0 0) 2305843004918726658 = limbs68 858993458 1717986917 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*1152921502459363329) = limbs68 858993458 1717986917 0 0
  rw [qpow4_even68,fallbackPower_false_step05968]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 61/123; source exponent prefix 4611686009837453317. -/
theorem fallbackPower_false_step06168 : qpow4 (limbs68 3 1 0 0) 4611686009837453317 = limbs68 2061584301 1546188229 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*2305843004918726658+1) = limbs68 2061584301 1546188229 0 0
  rw [qpow4_odd68,fallbackPower_false_step06068]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 62/123; source exponent prefix 9223372019674906635. -/
theorem fallbackPower_false_step06268 : qpow4 (limbs68 3 1 0 0) 9223372019674906635 = limbs68 1206026787 453548534 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*4611686009837453317+1) = limbs68 1206026787 453548534 0 0
  rw [qpow4_odd68,fallbackPower_false_step06168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 63/123; source exponent prefix 18446744039349813271. -/
theorem fallbackPower_false_step06368 : qpow4 (limbs68 3 1 0 0) 18446744039349813271 = limbs68 344016584 1357663307 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*9223372019674906635+1) = limbs68 344016584 1357663307 0 0
  rw [qpow4_odd68,fallbackPower_false_step06268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 64/123; source exponent prefix 36893488078699626543. -/
theorem fallbackPower_false_step06468 : qpow4 (limbs68 3 1 0 0) 36893488078699626543 = limbs68 675550027 2039990224 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*18446744039349813271+1) = limbs68 675550027 2039990224 0 0
  rw [qpow4_odd68,fallbackPower_false_step06368]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 65/123; source exponent prefix 73786976157399253087. -/
theorem fallbackPower_false_step06568 : qpow4 (limbs68 3 1 0 0) 73786976157399253087 = limbs68 1271429572 65579399 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*36893488078699626543+1) = limbs68 1271429572 65579399 0 0
  rw [qpow4_odd68,fallbackPower_false_step06468]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_false_step05868
#print axioms fallbackPower_false_step05968
#print axioms fallbackPower_false_step06068
#print axioms fallbackPower_false_step06168
#print axioms fallbackPower_false_step06268
#print axioms fallbackPower_false_step06368
#print axioms fallbackPower_false_step06468
#print axioms fallbackPower_false_step06568
/-- Binary cell 58/123; source exponent prefix 576460751229681664. -/
theorem fallbackPower_true_step05868 : qpow4 (limbs68 4 1 2 0) 576460751229681664 = limbs68 512489523 284153538 1495164435 608802953 := by
  change qpow4 (limbs68 4 1 2 0) (2*288230375614840832) = limbs68 512489523 284153538 1495164435 608802953
  rw [qpow4_even68,fallbackPower_true_step05768]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 59/123; source exponent prefix 1152921502459363329. -/
theorem fallbackPower_true_step05968 : qpow4 (limbs68 4 1 2 0) 1152921502459363329 = limbs68 2108598264 2023475159 339979013 589148553 := by
  change qpow4 (limbs68 4 1 2 0) (2*576460751229681664+1) = limbs68 2108598264 2023475159 339979013 589148553
  rw [qpow4_odd68,fallbackPower_true_step05868]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 60/123; source exponent prefix 2305843004918726658. -/
theorem fallbackPower_true_step06068 : qpow4 (limbs68 4 1 2 0) 2305843004918726658 = limbs68 69490192 1548209273 1021115982 1478739788 := by
  change qpow4 (limbs68 4 1 2 0) (2*1152921502459363329) = limbs68 69490192 1548209273 1021115982 1478739788
  rw [qpow4_even68,fallbackPower_true_step05968]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 61/123; source exponent prefix 4611686009837453317. -/
theorem fallbackPower_true_step06168 : qpow4 (limbs68 4 1 2 0) 4611686009837453317 = limbs68 1039690783 942418073 1303984007 906271936 := by
  change qpow4 (limbs68 4 1 2 0) (2*2305843004918726658+1) = limbs68 1039690783 942418073 1303984007 906271936
  rw [qpow4_odd68,fallbackPower_true_step06068]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 62/123; source exponent prefix 9223372019674906635. -/
theorem fallbackPower_true_step06268 : qpow4 (limbs68 4 1 2 0) 9223372019674906635 = limbs68 234007937 1196382709 1094106576 349071085 := by
  change qpow4 (limbs68 4 1 2 0) (2*4611686009837453317+1) = limbs68 234007937 1196382709 1094106576 349071085
  rw [qpow4_odd68,fallbackPower_true_step06168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 63/123; source exponent prefix 18446744039349813271. -/
theorem fallbackPower_true_step06368 : qpow4 (limbs68 4 1 2 0) 18446744039349813271 = limbs68 1377415367 252812021 447977942 589354783 := by
  change qpow4 (limbs68 4 1 2 0) (2*9223372019674906635+1) = limbs68 1377415367 252812021 447977942 589354783
  rw [qpow4_odd68,fallbackPower_true_step06268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 64/123; source exponent prefix 36893488078699626543. -/
theorem fallbackPower_true_step06468 : qpow4 (limbs68 4 1 2 0) 36893488078699626543 = limbs68 1908533208 77045763 449028750 1887587846 := by
  change qpow4 (limbs68 4 1 2 0) (2*18446744039349813271+1) = limbs68 1908533208 77045763 449028750 1887587846
  rw [qpow4_odd68,fallbackPower_true_step06368]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 65/123; source exponent prefix 73786976157399253087. -/
theorem fallbackPower_true_step06568 : qpow4 (limbs68 4 1 2 0) 73786976157399253087 = limbs68 1281232964 1505022354 2003430362 479570384 := by
  change qpow4 (limbs68 4 1 2 0) (2*36893488078699626543+1) = limbs68 1281232964 1505022354 2003430362 479570384
  rw [qpow4_odd68,fallbackPower_true_step06468]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_true_step05868
#print axioms fallbackPower_true_step05968
#print axioms fallbackPower_true_step06068
#print axioms fallbackPower_true_step06168
#print axioms fallbackPower_true_step06268
#print axioms fallbackPower_true_step06368
#print axioms fallbackPower_true_step06468
#print axioms fallbackPower_true_step06568
end PTOP.AspisPrivacyCertificate62
