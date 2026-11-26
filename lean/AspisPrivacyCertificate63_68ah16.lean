import AspisPrivacyCertificate63_68ah15

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Semantic
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Binary cell 122/123; source exponent prefix 10633823946472286368499430134843965439. -/
theorem fallbackPower_false_step12268 : qpow4 (limbs68 3 1 0 0) 10633823946472286368499430134843965439 = limbs68 214748365 644245094 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*5316911973236143184249715067421982719+1) = limbs68 214748365 644245094 0 0
  rw [qpow4_odd68,fallbackPower_false_step12168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 123/123; source exponent prefix 21267647892944572736998860269687930879. -/
theorem fallbackPower_false_step12368 : qpow4 (limbs68 3 1 0 0) 21267647892944572736998860269687930879 = limbs68 214748365 644245094 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*10633823946472286368499430134843965439+1) = limbs68 214748365 644245094 0 0
  rw [qpow4_odd68,fallbackPower_false_step12268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_false_step12268
#print axioms fallbackPower_false_step12368
/-- Binary cell 122/123; source exponent prefix 10633823946472286368499430134843965439. -/
theorem fallbackPower_true_step12268 : qpow4 (limbs68 4 1 2 0) 10633823946472286368499430134843965439 = limbs68 363420309 99114630 1585834078 627725989 := by
  change qpow4 (limbs68 4 1 2 0) (2*5316911973236143184249715067421982719+1) = limbs68 363420309 99114630 1585834078 627725989
  rw [qpow4_odd68,fallbackPower_true_step12168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 123/123; source exponent prefix 21267647892944572736998860269687930879. -/
theorem fallbackPower_true_step12368 : qpow4 (limbs68 4 1 2 0) 21267647892944572736998860269687930879 = limbs68 1784063338 2048369017 561649569 1519757658 := by
  change qpow4 (limbs68 4 1 2 0) (2*10633823946472286368499430134843965439+1) = limbs68 1784063338 2048369017 561649569 1519757658
  rw [qpow4_odd68,fallbackPower_true_step12268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_true_step12268
#print axioms fallbackPower_true_step12368
end PTOP.AspisPrivacyCertificate62
