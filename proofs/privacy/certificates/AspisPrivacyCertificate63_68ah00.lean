import AspisPrivacyCertificate63_68ag

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Semantic
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Binary cell 1/123; source exponent prefix 3. -/
theorem fallbackPower_false_step00168 : qpow4 (limbs68 3 1 0 0) 3 = limbs68 18 26 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*1+1) = limbs68 18 26 0 0
  rw [qpow4_odd68,limb_power_one68]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_false_step00168
/-- Binary cell 1/123; source exponent prefix 3. -/
theorem fallbackPower_true_step00168 : qpow4 (limbs68 4 1 2 0) 3 = limbs68 136 119 106 56 := by
  change qpow4 (limbs68 4 1 2 0) (2*1+1) = limbs68 136 119 106 56
  rw [qpow4_odd68,limb_power_one68]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_true_step00168
end PTOP.AspisPrivacyCertificate62
