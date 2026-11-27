import AspisPrivacyCertificate63_68ah02

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Semantic
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Binary cell 18/123; source exponent prefix 524287. -/
theorem fallbackPower_false_step01868 : qpow4 (limbs68 3 1 0 0) 524287 = limbs68 2038128973 1460610703 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*262143+1) = limbs68 2038128973 1460610703 0 0
  rw [qpow4_odd68,fallbackPower_false_step01768]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 19/123; source exponent prefix 1048575. -/
theorem fallbackPower_false_step01968 : qpow4 (limbs68 3 1 0 0) 1048575 = limbs68 75063162 461237548 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*524287+1) = limbs68 75063162 461237548 0 0
  rw [qpow4_odd68,fallbackPower_false_step01868]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 20/123; source exponent prefix 2097151. -/
theorem fallbackPower_false_step02068 : qpow4 (limbs68 3 1 0 0) 2097151 = limbs68 199779128 758111040 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*1048575+1) = limbs68 199779128 758111040 0 0
  rw [qpow4_odd68,fallbackPower_false_step01968]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 21/123; source exponent prefix 4194303. -/
theorem fallbackPower_false_step02168 : qpow4 (limbs68 3 1 0 0) 4194303 = limbs68 1251297344 513332942 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*2097151+1) = limbs68 1251297344 513332942 0 0
  rw [qpow4_odd68,fallbackPower_false_step02068]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 22/123; source exponent prefix 8388607. -/
theorem fallbackPower_false_step02268 : qpow4 (limbs68 3 1 0 0) 8388607 = limbs68 969962580 1749420519 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*4194303+1) = limbs68 969962580 1749420519 0 0
  rw [qpow4_odd68,fallbackPower_false_step02168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 23/123; source exponent prefix 16777215. -/
theorem fallbackPower_false_step02368 : qpow4 (limbs68 3 1 0 0) 16777215 = limbs68 888257482 2136391296 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*8388607+1) = limbs68 888257482 2136391296 0 0
  rw [qpow4_odd68,fallbackPower_false_step02268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 24/123; source exponent prefix 33554431. -/
theorem fallbackPower_false_step02468 : qpow4 (limbs68 3 1 0 0) 33554431 = limbs68 1628690937 137072355 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*16777215+1) = limbs68 1628690937 137072355 0 0
  rw [qpow4_odd68,fallbackPower_false_step02368]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 25/123; source exponent prefix 67108863. -/
theorem fallbackPower_false_step02568 : qpow4 (limbs68 3 1 0 0) 67108863 = limbs68 702731801 517216867 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*33554431+1) = limbs68 702731801 517216867 0 0
  rw [qpow4_odd68,fallbackPower_false_step02468]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_false_step01868
#print axioms fallbackPower_false_step01968
#print axioms fallbackPower_false_step02068
#print axioms fallbackPower_false_step02168
#print axioms fallbackPower_false_step02268
#print axioms fallbackPower_false_step02368
#print axioms fallbackPower_false_step02468
#print axioms fallbackPower_false_step02568
/-- Binary cell 18/123; source exponent prefix 524287. -/
theorem fallbackPower_true_step01868 : qpow4 (limbs68 4 1 2 0) 524287 = limbs68 1050112937 1483951908 1765509698 1579364423 := by
  change qpow4 (limbs68 4 1 2 0) (2*262143+1) = limbs68 1050112937 1483951908 1765509698 1579364423
  rw [qpow4_odd68,fallbackPower_true_step01768]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 19/123; source exponent prefix 1048575. -/
theorem fallbackPower_true_step01968 : qpow4 (limbs68 4 1 2 0) 1048575 = limbs68 314798934 546104757 339149174 17755843 := by
  change qpow4 (limbs68 4 1 2 0) (2*524287+1) = limbs68 314798934 546104757 339149174 17755843
  rw [qpow4_odd68,fallbackPower_true_step01868]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 20/123; source exponent prefix 2097151. -/
theorem fallbackPower_true_step02068 : qpow4 (limbs68 4 1 2 0) 2097151 = limbs68 2146346906 1755799674 1519345055 1979164809 := by
  change qpow4 (limbs68 4 1 2 0) (2*1048575+1) = limbs68 2146346906 1755799674 1519345055 1979164809
  rw [qpow4_odd68,fallbackPower_true_step01968]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 21/123; source exponent prefix 4194303. -/
theorem fallbackPower_true_step02168 : qpow4 (limbs68 4 1 2 0) 4194303 = limbs68 1882479470 1869249303 1227586077 1996377462 := by
  change qpow4 (limbs68 4 1 2 0) (2*2097151+1) = limbs68 1882479470 1869249303 1227586077 1996377462
  rw [qpow4_odd68,fallbackPower_true_step02068]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 22/123; source exponent prefix 8388607. -/
theorem fallbackPower_true_step02268 : qpow4 (limbs68 4 1 2 0) 8388607 = limbs68 473538179 1545660253 1566440673 859291047 := by
  change qpow4 (limbs68 4 1 2 0) (2*4194303+1) = limbs68 473538179 1545660253 1566440673 859291047
  rw [qpow4_odd68,fallbackPower_true_step02168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 23/123; source exponent prefix 16777215. -/
theorem fallbackPower_true_step02368 : qpow4 (limbs68 4 1 2 0) 16777215 = limbs68 701776358 596135767 1849435930 480644632 := by
  change qpow4 (limbs68 4 1 2 0) (2*8388607+1) = limbs68 701776358 596135767 1849435930 480644632
  rw [qpow4_odd68,fallbackPower_true_step02268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 24/123; source exponent prefix 33554431. -/
theorem fallbackPower_true_step02468 : qpow4 (limbs68 4 1 2 0) 33554431 = limbs68 76572132 661956780 834310465 346074454 := by
  change qpow4 (limbs68 4 1 2 0) (2*16777215+1) = limbs68 76572132 661956780 834310465 346074454
  rw [qpow4_odd68,fallbackPower_true_step02368]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 25/123; source exponent prefix 67108863. -/
theorem fallbackPower_true_step02568 : qpow4 (limbs68 4 1 2 0) 67108863 = limbs68 960403162 856064747 1916888882 539920316 := by
  change qpow4 (limbs68 4 1 2 0) (2*33554431+1) = limbs68 960403162 856064747 1916888882 539920316
  rw [qpow4_odd68,fallbackPower_true_step02468]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_true_step01868
#print axioms fallbackPower_true_step01968
#print axioms fallbackPower_true_step02068
#print axioms fallbackPower_true_step02168
#print axioms fallbackPower_true_step02268
#print axioms fallbackPower_true_step02368
#print axioms fallbackPower_true_step02468
#print axioms fallbackPower_true_step02568
end PTOP.AspisPrivacyCertificate62
