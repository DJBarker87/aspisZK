import AspisPrivacyCertificate63_68ah11

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Semantic
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Binary cell 90/123; source exponent prefix 2475880073959074534592086014. -/
theorem fallbackPower_false_step09068 : qpow4 (limbs68 3 1 0 0) 2475880073959074534592086014 = limbs68 1284217435 996462031 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*1237940036979537267296043007) = limbs68 1284217435 996462031 0 0
  rw [qpow4_even68,fallbackPower_false_step08968]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 91/123; source exponent prefix 4951760147918149069184172029. -/
theorem fallbackPower_false_step09168 : qpow4 (limbs68 3 1 0 0) 4951760147918149069184172029 = limbs68 128849019 1245540515 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*2475880073959074534592086014+1) = limbs68 128849019 1245540515 0 0
  rw [qpow4_odd68,fallbackPower_false_step09068]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 92/123; source exponent prefix 9903520295836298138368344059. -/
theorem fallbackPower_false_step09268 : qpow4 (limbs68 3 1 0 0) 9903520295836298138368344059 = limbs68 1709396983 1348619730 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*4951760147918149069184172029+1) = limbs68 1709396983 1348619730 0 0
  rw [qpow4_odd68,fallbackPower_false_step09168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 93/123; source exponent prefix 19807040591672596276736688119. -/
theorem fallbackPower_false_step09368 : qpow4 (limbs68 3 1 0 0) 19807040591672596276736688119 = limbs68 1086111329 1399472143 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*9903520295836298138368344059+1) = limbs68 1086111329 1399472143 0 0
  rw [qpow4_odd68,fallbackPower_false_step09268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 94/123; source exponent prefix 39614081183345192553473376239. -/
theorem fallbackPower_false_step09468 : qpow4 (limbs68 3 1 0 0) 39614081183345192553473376239 = limbs68 1743512630 1208189006 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*19807040591672596276736688119+1) = limbs68 1743512630 1208189006 0 0
  rw [qpow4_odd68,fallbackPower_false_step09368]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 95/123; source exponent prefix 79228162366690385106946752479. -/
theorem fallbackPower_false_step09568 : qpow4 (limbs68 3 1 0 0) 79228162366690385106946752479 = limbs68 1723890310 1992682576 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*39614081183345192553473376239+1) = limbs68 1723890310 1992682576 0 0
  rw [qpow4_odd68,fallbackPower_false_step09468]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 96/123; source exponent prefix 158456324733380770213893504959. -/
theorem fallbackPower_false_step09668 : qpow4 (limbs68 3 1 0 0) 158456324733380770213893504959 = limbs68 886192840 1007093938 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*79228162366690385106946752479+1) = limbs68 886192840 1007093938 0 0
  rw [qpow4_odd68,fallbackPower_false_step09568]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 97/123; source exponent prefix 316912649466761540427787009919. -/
theorem fallbackPower_false_step09768 : qpow4 (limbs68 3 1 0 0) 316912649466761540427787009919 = limbs68 657878929 247503668 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*158456324733380770213893504959+1) = limbs68 657878929 247503668 0 0
  rw [qpow4_odd68,fallbackPower_false_step09668]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_false_step09068
#print axioms fallbackPower_false_step09168
#print axioms fallbackPower_false_step09268
#print axioms fallbackPower_false_step09368
#print axioms fallbackPower_false_step09468
#print axioms fallbackPower_false_step09568
#print axioms fallbackPower_false_step09668
#print axioms fallbackPower_false_step09768
/-- Binary cell 90/123; source exponent prefix 2475880073959074534592086014. -/
theorem fallbackPower_true_step09068 : qpow4 (limbs68 4 1 2 0) 2475880073959074534592086014 = limbs68 1955483036 2085508411 1688434150 876371049 := by
  change qpow4 (limbs68 4 1 2 0) (2*1237940036979537267296043007) = limbs68 1955483036 2085508411 1688434150 876371049
  rw [qpow4_even68,fallbackPower_true_step08968]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 91/123; source exponent prefix 4951760147918149069184172029. -/
theorem fallbackPower_true_step09168 : qpow4 (limbs68 4 1 2 0) 4951760147918149069184172029 = limbs68 102711465 2147391514 456966302 2033288138 := by
  change qpow4 (limbs68 4 1 2 0) (2*2475880073959074534592086014+1) = limbs68 102711465 2147391514 456966302 2033288138
  rw [qpow4_odd68,fallbackPower_true_step09068]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 92/123; source exponent prefix 9903520295836298138368344059. -/
theorem fallbackPower_true_step09268 : qpow4 (limbs68 4 1 2 0) 9903520295836298138368344059 = limbs68 1745434046 31513369 438137492 948450766 := by
  change qpow4 (limbs68 4 1 2 0) (2*4951760147918149069184172029+1) = limbs68 1745434046 31513369 438137492 948450766
  rw [qpow4_odd68,fallbackPower_true_step09168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 93/123; source exponent prefix 19807040591672596276736688119. -/
theorem fallbackPower_true_step09368 : qpow4 (limbs68 4 1 2 0) 19807040591672596276736688119 = limbs68 1045446258 890991649 1171718688 335316327 := by
  change qpow4 (limbs68 4 1 2 0) (2*9903520295836298138368344059+1) = limbs68 1045446258 890991649 1171718688 335316327
  rw [qpow4_odd68,fallbackPower_true_step09268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 94/123; source exponent prefix 39614081183345192553473376239. -/
theorem fallbackPower_true_step09468 : qpow4 (limbs68 4 1 2 0) 39614081183345192553473376239 = limbs68 1988871346 2119222303 1467514189 1257864860 := by
  change qpow4 (limbs68 4 1 2 0) (2*19807040591672596276736688119+1) = limbs68 1988871346 2119222303 1467514189 1257864860
  rw [qpow4_odd68,fallbackPower_true_step09368]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 95/123; source exponent prefix 79228162366690385106946752479. -/
theorem fallbackPower_true_step09568 : qpow4 (limbs68 4 1 2 0) 79228162366690385106946752479 = limbs68 2099843006 1377539295 744613651 735689675 := by
  change qpow4 (limbs68 4 1 2 0) (2*39614081183345192553473376239+1) = limbs68 2099843006 1377539295 744613651 735689675
  rw [qpow4_odd68,fallbackPower_true_step09468]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 96/123; source exponent prefix 158456324733380770213893504959. -/
theorem fallbackPower_true_step09668 : qpow4 (limbs68 4 1 2 0) 158456324733380770213893504959 = limbs68 1445069900 1184104911 317563753 2012911165 := by
  change qpow4 (limbs68 4 1 2 0) (2*79228162366690385106946752479+1) = limbs68 1445069900 1184104911 317563753 2012911165
  rw [qpow4_odd68,fallbackPower_true_step09568]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 97/123; source exponent prefix 316912649466761540427787009919. -/
theorem fallbackPower_true_step09768 : qpow4 (limbs68 4 1 2 0) 316912649466761540427787009919 = limbs68 1098556442 2045353750 2021498894 1693173872 := by
  change qpow4 (limbs68 4 1 2 0) (2*158456324733380770213893504959+1) = limbs68 1098556442 2045353750 2021498894 1693173872
  rw [qpow4_odd68,fallbackPower_true_step09668]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_true_step09068
#print axioms fallbackPower_true_step09168
#print axioms fallbackPower_true_step09268
#print axioms fallbackPower_true_step09368
#print axioms fallbackPower_true_step09468
#print axioms fallbackPower_true_step09568
#print axioms fallbackPower_true_step09668
#print axioms fallbackPower_true_step09768
end PTOP.AspisPrivacyCertificate62
