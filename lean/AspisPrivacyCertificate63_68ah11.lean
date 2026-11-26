import AspisPrivacyCertificate63_68ah10

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Semantic
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Binary cell 82/123; source exponent prefix 9671406538902634900750335. -/
theorem fallbackPower_false_step08268 : qpow4 (limbs68 3 1 0 0) 9671406538902634900750335 = limbs68 1884346853 2009171347 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*4835703269451317450375167+1) = limbs68 1884346853 2009171347 0 0
  rw [qpow4_odd68,fallbackPower_false_step08168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 83/123; source exponent prefix 19342813077805269801500671. -/
theorem fallbackPower_false_step08368 : qpow4 (limbs68 3 1 0 0) 19342813077805269801500671 = limbs68 1753997630 736301825 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*9671406538902634900750335+1) = limbs68 1753997630 736301825 0 0
  rw [qpow4_odd68,fallbackPower_false_step08268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 84/123; source exponent prefix 38685626155610539603001343. -/
theorem fallbackPower_false_step08468 : qpow4 (limbs68 3 1 0 0) 38685626155610539603001343 = limbs68 1272190944 1731087179 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*19342813077805269801500671+1) = limbs68 1272190944 1731087179 0 0
  rw [qpow4_odd68,fallbackPower_false_step08368]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 85/123; source exponent prefix 77371252311221079206002687. -/
theorem fallbackPower_false_step08568 : qpow4 (limbs68 3 1 0 0) 77371252311221079206002687 = limbs68 1956483899 820682113 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*38685626155610539603001343+1) = limbs68 1956483899 820682113 0 0
  rw [qpow4_odd68,fallbackPower_false_step08468]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 86/123; source exponent prefix 154742504622442158412005375. -/
theorem fallbackPower_false_step08668 : qpow4 (limbs68 3 1 0 0) 154742504622442158412005375 = limbs68 791788239 1426281550 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*77371252311221079206002687+1) = limbs68 791788239 1426281550 0 0
  rw [qpow4_odd68,fallbackPower_false_step08568]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 87/123; source exponent prefix 309485009244884316824010751. -/
theorem fallbackPower_false_step08768 : qpow4 (limbs68 3 1 0 0) 309485009244884316824010751 = limbs68 340318580 1949885517 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*154742504622442158412005375+1) = limbs68 340318580 1949885517 0 0
  rw [qpow4_odd68,fallbackPower_false_step08668]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 88/123; source exponent prefix 618970018489768633648021503. -/
theorem fallbackPower_false_step08868 : qpow4 (limbs68 3 1 0 0) 618970018489768633648021503 = limbs68 206928174 1788533193 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*309485009244884316824010751+1) = limbs68 206928174 1788533193 0 0
  rw [qpow4_odd68,fallbackPower_false_step08768]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 89/123; source exponent prefix 1237940036979537267296043007. -/
theorem fallbackPower_false_step08968 : qpow4 (limbs68 3 1 0 0) 1237940036979537267296043007 = limbs68 672391687 802700273 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*618970018489768633648021503+1) = limbs68 672391687 802700273 0 0
  rw [qpow4_odd68,fallbackPower_false_step08868]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_false_step08268
#print axioms fallbackPower_false_step08368
#print axioms fallbackPower_false_step08468
#print axioms fallbackPower_false_step08568
#print axioms fallbackPower_false_step08668
#print axioms fallbackPower_false_step08768
#print axioms fallbackPower_false_step08868
#print axioms fallbackPower_false_step08968
/-- Binary cell 82/123; source exponent prefix 9671406538902634900750335. -/
theorem fallbackPower_true_step08268 : qpow4 (limbs68 4 1 2 0) 9671406538902634900750335 = limbs68 2017718226 731453929 1282785906 762240727 := by
  change qpow4 (limbs68 4 1 2 0) (2*4835703269451317450375167+1) = limbs68 2017718226 731453929 1282785906 762240727
  rw [qpow4_odd68,fallbackPower_true_step08168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 83/123; source exponent prefix 19342813077805269801500671. -/
theorem fallbackPower_true_step08368 : qpow4 (limbs68 4 1 2 0) 19342813077805269801500671 = limbs68 1884138920 161259347 1982699014 2015191724 := by
  change qpow4 (limbs68 4 1 2 0) (2*9671406538902634900750335+1) = limbs68 1884138920 161259347 1982699014 2015191724
  rw [qpow4_odd68,fallbackPower_true_step08268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 84/123; source exponent prefix 38685626155610539603001343. -/
theorem fallbackPower_true_step08468 : qpow4 (limbs68 4 1 2 0) 38685626155610539603001343 = limbs68 1021973214 532922038 366964832 1614165669 := by
  change qpow4 (limbs68 4 1 2 0) (2*19342813077805269801500671+1) = limbs68 1021973214 532922038 366964832 1614165669
  rw [qpow4_odd68,fallbackPower_true_step08368]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 85/123; source exponent prefix 77371252311221079206002687. -/
theorem fallbackPower_true_step08568 : qpow4 (limbs68 4 1 2 0) 77371252311221079206002687 = limbs68 355007694 552799667 1477298705 700217900 := by
  change qpow4 (limbs68 4 1 2 0) (2*38685626155610539603001343+1) = limbs68 355007694 552799667 1477298705 700217900
  rw [qpow4_odd68,fallbackPower_true_step08468]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 86/123; source exponent prefix 154742504622442158412005375. -/
theorem fallbackPower_true_step08668 : qpow4 (limbs68 4 1 2 0) 154742504622442158412005375 = limbs68 1435105155 1344234191 159023453 1544492093 := by
  change qpow4 (limbs68 4 1 2 0) (2*77371252311221079206002687+1) = limbs68 1435105155 1344234191 159023453 1544492093
  rw [qpow4_odd68,fallbackPower_true_step08568]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 87/123; source exponent prefix 309485009244884316824010751. -/
theorem fallbackPower_true_step08768 : qpow4 (limbs68 4 1 2 0) 309485009244884316824010751 = limbs68 731957458 880549640 606611810 1336311586 := by
  change qpow4 (limbs68 4 1 2 0) (2*154742504622442158412005375+1) = limbs68 731957458 880549640 606611810 1336311586
  rw [qpow4_odd68,fallbackPower_true_step08668]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 88/123; source exponent prefix 618970018489768633648021503. -/
theorem fallbackPower_true_step08868 : qpow4 (limbs68 4 1 2 0) 618970018489768633648021503 = limbs68 928654258 536883379 1850612417 1236190921 := by
  change qpow4 (limbs68 4 1 2 0) (2*309485009244884316824010751+1) = limbs68 928654258 536883379 1850612417 1236190921
  rw [qpow4_odd68,fallbackPower_true_step08768]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 89/123; source exponent prefix 1237940036979537267296043007. -/
theorem fallbackPower_true_step08968 : qpow4 (limbs68 4 1 2 0) 1237940036979537267296043007 = limbs68 355005181 1336232342 1723299288 1432729033 := by
  change qpow4 (limbs68 4 1 2 0) (2*618970018489768633648021503+1) = limbs68 355005181 1336232342 1723299288 1432729033
  rw [qpow4_odd68,fallbackPower_true_step08868]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_true_step08268
#print axioms fallbackPower_true_step08368
#print axioms fallbackPower_true_step08468
#print axioms fallbackPower_true_step08568
#print axioms fallbackPower_true_step08668
#print axioms fallbackPower_true_step08768
#print axioms fallbackPower_true_step08868
#print axioms fallbackPower_true_step08968
end PTOP.AspisPrivacyCertificate62
