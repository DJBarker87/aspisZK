import AspisPrivacyCertificate63_68ah13

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Semantic
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Binary cell 106/123; source exponent prefix 162259276526981908699026949079039. -/
theorem fallbackPower_false_step10668 : qpow4 (limbs68 3 1 0 0) 162259276526981908699026949079039 = limbs68 1766006414 220916641 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*81129638263490954349513474539519+1) = limbs68 1766006414 220916641 0 0
  rw [qpow4_odd68,fallbackPower_false_step10568]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 107/123; source exponent prefix 324518553053963817398053898158079. -/
theorem fallbackPower_false_step10768 : qpow4 (limbs68 3 1 0 0) 324518553053963817398053898158079 = limbs68 1168697176 1237986254 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*162259276526981908699026949079039+1) = limbs68 1168697176 1237986254 0 0
  rw [qpow4_odd68,fallbackPower_false_step10668]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 108/123; source exponent prefix 649037106107927634796107796316159. -/
theorem fallbackPower_false_step10868 : qpow4 (limbs68 3 1 0 0) 649037106107927634796107796316159 = limbs68 1095500850 227407449 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*324518553053963817398053898158079+1) = limbs68 1095500850 227407449 0 0
  rw [qpow4_odd68,fallbackPower_false_step10768]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 109/123; source exponent prefix 1298074212215855269592215592632319. -/
theorem fallbackPower_false_step10968 : qpow4 (limbs68 3 1 0 0) 1298074212215855269592215592632319 = limbs68 1170590668 1812085769 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*649037106107927634796107796316159+1) = limbs68 1170590668 1812085769 0 0
  rw [qpow4_odd68,fallbackPower_false_step10868]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 110/123; source exponent prefix 2596148424431710539184431185264639. -/
theorem fallbackPower_false_step11068 : qpow4 (limbs68 3 1 0 0) 2596148424431710539184431185264639 = limbs68 4501225 604119532 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*1298074212215855269592215592632319+1) = limbs68 4501225 604119532 0 0
  rw [qpow4_odd68,fallbackPower_false_step10968]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 111/123; source exponent prefix 5192296848863421078368862370529279. -/
theorem fallbackPower_false_step11168 : qpow4 (limbs68 3 1 0 0) 5192296848863421078368862370529279 = limbs68 1332231284 1401515276 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*2596148424431710539184431185264639+1) = limbs68 1332231284 1401515276 0 0
  rw [qpow4_odd68,fallbackPower_false_step11068]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 112/123; source exponent prefix 10384593697726842156737724741058559. -/
theorem fallbackPower_false_step11268 : qpow4 (limbs68 3 1 0 0) 10384593697726842156737724741058559 = limbs68 752781289 757332393 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*5192296848863421078368862370529279+1) = limbs68 752781289 757332393 0 0
  rw [qpow4_odd68,fallbackPower_false_step11168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 113/123; source exponent prefix 20769187395453684313475449482117119. -/
theorem fallbackPower_false_step11368 : qpow4 (limbs68 3 1 0 0) 20769187395453684313475449482117119 = limbs68 228146574 1997387502 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*10384593697726842156737724741058559+1) = limbs68 228146574 1997387502 0 0
  rw [qpow4_odd68,fallbackPower_false_step11268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_false_step10668
#print axioms fallbackPower_false_step10768
#print axioms fallbackPower_false_step10868
#print axioms fallbackPower_false_step10968
#print axioms fallbackPower_false_step11068
#print axioms fallbackPower_false_step11168
#print axioms fallbackPower_false_step11268
#print axioms fallbackPower_false_step11368
/-- Binary cell 106/123; source exponent prefix 162259276526981908699026949079039. -/
theorem fallbackPower_true_step10668 : qpow4 (limbs68 4 1 2 0) 162259276526981908699026949079039 = limbs68 1458569957 2034970791 1348012024 1866737069 := by
  change qpow4 (limbs68 4 1 2 0) (2*81129638263490954349513474539519+1) = limbs68 1458569957 2034970791 1348012024 1866737069
  rw [qpow4_odd68,fallbackPower_true_step10568]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 107/123; source exponent prefix 324518553053963817398053898158079. -/
theorem fallbackPower_true_step10768 : qpow4 (limbs68 4 1 2 0) 324518553053963817398053898158079 = limbs68 1346990945 585442341 181504311 1272515487 := by
  change qpow4 (limbs68 4 1 2 0) (2*162259276526981908699026949079039+1) = limbs68 1346990945 585442341 181504311 1272515487
  rw [qpow4_odd68,fallbackPower_true_step10668]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 108/123; source exponent prefix 649037106107927634796107796316159. -/
theorem fallbackPower_true_step10868 : qpow4 (limbs68 4 1 2 0) 649037106107927634796107796316159 = limbs68 1352880197 913579628 519096214 487177956 := by
  change qpow4 (limbs68 4 1 2 0) (2*324518553053963817398053898158079+1) = limbs68 1352880197 913579628 519096214 487177956
  rw [qpow4_odd68,fallbackPower_true_step10768]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 109/123; source exponent prefix 1298074212215855269592215592632319. -/
theorem fallbackPower_true_step10968 : qpow4 (limbs68 4 1 2 0) 1298074212215855269592215592632319 = limbs68 1002719426 1540175114 1873386312 909049512 := by
  change qpow4 (limbs68 4 1 2 0) (2*649037106107927634796107796316159+1) = limbs68 1002719426 1540175114 1873386312 909049512
  rw [qpow4_odd68,fallbackPower_true_step10868]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 110/123; source exponent prefix 2596148424431710539184431185264639. -/
theorem fallbackPower_true_step11068 : qpow4 (limbs68 4 1 2 0) 2596148424431710539184431185264639 = limbs68 1342829351 2082171908 1144279984 820327697 := by
  change qpow4 (limbs68 4 1 2 0) (2*1298074212215855269592215592632319+1) = limbs68 1342829351 2082171908 1144279984 820327697
  rw [qpow4_odd68,fallbackPower_true_step10968]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 111/123; source exponent prefix 5192296848863421078368862370529279. -/
theorem fallbackPower_true_step11168 : qpow4 (limbs68 4 1 2 0) 5192296848863421078368862370529279 = limbs68 684375061 434138301 1900672268 381504606 := by
  change qpow4 (limbs68 4 1 2 0) (2*2596148424431710539184431185264639+1) = limbs68 684375061 434138301 1900672268 381504606
  rw [qpow4_odd68,fallbackPower_true_step11068]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 112/123; source exponent prefix 10384593697726842156737724741058559. -/
theorem fallbackPower_true_step11268 : qpow4 (limbs68 4 1 2 0) 10384593697726842156737724741058559 = limbs68 664535370 310477934 408686062 816331341 := by
  change qpow4 (limbs68 4 1 2 0) (2*5192296848863421078368862370529279+1) = limbs68 664535370 310477934 408686062 816331341
  rw [qpow4_odd68,fallbackPower_true_step11168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 113/123; source exponent prefix 20769187395453684313475449482117119. -/
theorem fallbackPower_true_step11368 : qpow4 (limbs68 4 1 2 0) 20769187395453684313475449482117119 = limbs68 6183525 5299658 880724589 1387781759 := by
  change qpow4 (limbs68 4 1 2 0) (2*10384593697726842156737724741058559+1) = limbs68 6183525 5299658 880724589 1387781759
  rw [qpow4_odd68,fallbackPower_true_step11268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_true_step10668
#print axioms fallbackPower_true_step10768
#print axioms fallbackPower_true_step10868
#print axioms fallbackPower_true_step10968
#print axioms fallbackPower_true_step11068
#print axioms fallbackPower_true_step11168
#print axioms fallbackPower_true_step11268
#print axioms fallbackPower_true_step11368
end PTOP.AspisPrivacyCertificate62
