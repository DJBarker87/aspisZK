import AspisPrivacyCertificate63_68ah12

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Semantic
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Binary cell 98/123; source exponent prefix 633825298933523080855574019839. -/
theorem fallbackPower_false_step09868 : qpow4 (limbs68 3 1 0 0) 633825298933523080855574019839 = limbs68 1112036116 1699055632 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*316912649466761540427787009919+1) = limbs68 1112036116 1699055632 0 0
  rw [qpow4_odd68,fallbackPower_false_step09768]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 99/123; source exponent prefix 1267650597867046161711148039679. -/
theorem fallbackPower_false_step09968 : qpow4 (limbs68 3 1 0 0) 1267650597867046161711148039679 = limbs68 191740754 140849180 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*633825298933523080855574019839+1) = limbs68 191740754 140849180 0 0
  rw [qpow4_odd68,fallbackPower_false_step09868]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 100/123; source exponent prefix 2535301195734092323422296079359. -/
theorem fallbackPower_false_step10068 : qpow4 (limbs68 3 1 0 0) 2535301195734092323422296079359 = limbs68 2017227590 496316622 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*1267650597867046161711148039679+1) = limbs68 2017227590 496316622 0 0
  rw [qpow4_odd68,fallbackPower_false_step09968]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 101/123; source exponent prefix 5070602391468184646844592158719. -/
theorem fallbackPower_false_step10168 : qpow4 (limbs68 3 1 0 0) 5070602391468184646844592158719 = limbs68 1436043485 276009474 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*2535301195734092323422296079359+1) = limbs68 1436043485 276009474 0 0
  rw [qpow4_odd68,fallbackPower_false_step10068]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 102/123; source exponent prefix 10141204782936369293689184317439. -/
theorem fallbackPower_false_step10268 : qpow4 (limbs68 3 1 0 0) 10141204782936369293689184317439 = limbs68 1134785799 1969094555 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*5070602391468184646844592158719+1) = limbs68 1134785799 1969094555 0 0
  rw [qpow4_odd68,fallbackPower_false_step10168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 103/123; source exponent prefix 20282409565872738587378368634879. -/
theorem fallbackPower_false_step10368 : qpow4 (limbs68 3 1 0 0) 20282409565872738587378368634879 = limbs68 1005281732 391153543 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*10141204782936369293689184317439+1) = limbs68 1005281732 391153543 0 0
  rw [qpow4_odd68,fallbackPower_false_step10268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 104/123; source exponent prefix 40564819131745477174756737269759. -/
theorem fallbackPower_false_step10468 : qpow4 (limbs68 3 1 0 0) 40564819131745477174756737269759 = limbs68 585248888 1743876961 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*20282409565872738587378368634879+1) = limbs68 585248888 1743876961 0 0
  rw [qpow4_odd68,fallbackPower_false_step10368]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 105/123; source exponent prefix 81129638263490954349513474539519. -/
theorem fallbackPower_false_step10568 : qpow4 (limbs68 3 1 0 0) 81129638263490954349513474539519 = limbs68 1761653201 1210633350 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*40564819131745477174756737269759+1) = limbs68 1761653201 1210633350 0 0
  rw [qpow4_odd68,fallbackPower_false_step10468]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_false_step09868
#print axioms fallbackPower_false_step09968
#print axioms fallbackPower_false_step10068
#print axioms fallbackPower_false_step10168
#print axioms fallbackPower_false_step10268
#print axioms fallbackPower_false_step10368
#print axioms fallbackPower_false_step10468
#print axioms fallbackPower_false_step10568
/-- Binary cell 98/123; source exponent prefix 633825298933523080855574019839. -/
theorem fallbackPower_true_step09868 : qpow4 (limbs68 4 1 2 0) 633825298933523080855574019839 = limbs68 1742356301 506725603 131033386 1861362499 := by
  change qpow4 (limbs68 4 1 2 0) (2*316912649466761540427787009919+1) = limbs68 1742356301 506725603 131033386 1861362499
  rw [qpow4_odd68,fallbackPower_true_step09768]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 99/123; source exponent prefix 1267650597867046161711148039679. -/
theorem fallbackPower_true_step09968 : qpow4 (limbs68 4 1 2 0) 1267650597867046161711148039679 = limbs68 795246123 1871847807 668774816 2118107863 := by
  change qpow4 (limbs68 4 1 2 0) (2*633825298933523080855574019839+1) = limbs68 795246123 1871847807 668774816 2118107863
  rw [qpow4_odd68,fallbackPower_true_step09868]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 100/123; source exponent prefix 2535301195734092323422296079359. -/
theorem fallbackPower_true_step10068 : qpow4 (limbs68 4 1 2 0) 2535301195734092323422296079359 = limbs68 1807140464 1105665560 914341169 829194663 := by
  change qpow4 (limbs68 4 1 2 0) (2*1267650597867046161711148039679+1) = limbs68 1807140464 1105665560 914341169 829194663
  rw [qpow4_odd68,fallbackPower_true_step09968]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 101/123; source exponent prefix 5070602391468184646844592158719. -/
theorem fallbackPower_true_step10168 : qpow4 (limbs68 4 1 2 0) 5070602391468184646844592158719 = limbs68 814554115 2029675057 9507953 1667140042 := by
  change qpow4 (limbs68 4 1 2 0) (2*2535301195734092323422296079359+1) = limbs68 814554115 2029675057 9507953 1667140042
  rw [qpow4_odd68,fallbackPower_true_step10068]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 102/123; source exponent prefix 10141204782936369293689184317439. -/
theorem fallbackPower_true_step10268 : qpow4 (limbs68 4 1 2 0) 10141204782936369293689184317439 = limbs68 24299465 1118055241 1751867559 613618225 := by
  change qpow4 (limbs68 4 1 2 0) (2*5070602391468184646844592158719+1) = limbs68 24299465 1118055241 1751867559 613618225
  rw [qpow4_odd68,fallbackPower_true_step10168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 103/123; source exponent prefix 20282409565872738587378368634879. -/
theorem fallbackPower_true_step10368 : qpow4 (limbs68 4 1 2 0) 20282409565872738587378368634879 = limbs68 1545757414 87142327 904526085 267168227 := by
  change qpow4 (limbs68 4 1 2 0) (2*10141204782936369293689184317439+1) = limbs68 1545757414 87142327 904526085 267168227
  rw [qpow4_odd68,fallbackPower_true_step10268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 104/123; source exponent prefix 40564819131745477174756737269759. -/
theorem fallbackPower_true_step10468 : qpow4 (limbs68 4 1 2 0) 40564819131745477174756737269759 = limbs68 1102114941 992285648 754166429 925928304 := by
  change qpow4 (limbs68 4 1 2 0) (2*20282409565872738587378368634879+1) = limbs68 1102114941 992285648 754166429 925928304
  rw [qpow4_odd68,fallbackPower_true_step10368]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 105/123; source exponent prefix 81129638263490954349513474539519. -/
theorem fallbackPower_true_step10568 : qpow4 (limbs68 4 1 2 0) 81129638263490954349513474539519 = limbs68 471719614 1461319098 1374610350 2146913334 := by
  change qpow4 (limbs68 4 1 2 0) (2*40564819131745477174756737269759+1) = limbs68 471719614 1461319098 1374610350 2146913334
  rw [qpow4_odd68,fallbackPower_true_step10468]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_true_step09868
#print axioms fallbackPower_true_step09968
#print axioms fallbackPower_true_step10068
#print axioms fallbackPower_true_step10168
#print axioms fallbackPower_true_step10268
#print axioms fallbackPower_true_step10368
#print axioms fallbackPower_true_step10468
#print axioms fallbackPower_true_step10568
end PTOP.AspisPrivacyCertificate62
