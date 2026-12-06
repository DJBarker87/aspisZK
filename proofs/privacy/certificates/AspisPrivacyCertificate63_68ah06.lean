import AspisPrivacyCertificate63_68ah05

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Semantic
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Binary cell 42/123; source exponent prefix 8796093005824. -/
theorem fallbackPower_false_step04268 : qpow4 (limbs68 3 1 0 0) 8796093005824 = limbs68 351447564 1277340517 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*4398046502912) = limbs68 351447564 1277340517 0 0
  rw [qpow4_even68,fallbackPower_false_step04168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 43/123; source exponent prefix 17592186011648. -/
theorem fallbackPower_false_step04368 : qpow4 (limbs68 3 1 0 0) 17592186011648 = limbs68 875841274 448903274 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*8796093005824) = limbs68 875841274 448903274 0 0
  rw [qpow4_even68,fallbackPower_false_step04268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 44/123; source exponent prefix 35184372023296. -/
theorem fallbackPower_false_step04468 : qpow4 (limbs68 3 1 0 0) 35184372023296 = limbs68 1816385322 1142515696 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*17592186011648) = limbs68 1816385322 1142515696 0 0
  rw [qpow4_even68,fallbackPower_false_step04368]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 45/123; source exponent prefix 70368744046592. -/
theorem fallbackPower_false_step04568 : qpow4 (limbs68 3 1 0 0) 70368744046592 = limbs68 85470582 1606306224 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*35184372023296) = limbs68 85470582 1606306224 0 0
  rw [qpow4_even68,fallbackPower_false_step04468]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 46/123; source exponent prefix 140737488093184. -/
theorem fallbackPower_false_step04668 : qpow4 (limbs68 3 1 0 0) 140737488093184 = limbs68 1280520509 1643304799 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*70368744046592) = limbs68 1280520509 1643304799 0 0
  rw [qpow4_even68,fallbackPower_false_step04568]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 47/123; source exponent prefix 281474976186368. -/
theorem fallbackPower_false_step04768 : qpow4 (limbs68 3 1 0 0) 281474976186368 = limbs68 784914606 680964946 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*140737488093184) = limbs68 784914606 680964946 0 0
  rw [qpow4_even68,fallbackPower_false_step04668]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 48/123; source exponent prefix 562949952372736. -/
theorem fallbackPower_false_step04868 : qpow4 (limbs68 3 1 0 0) 562949952372736 = limbs68 298648931 1094833334 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*281474976186368) = limbs68 298648931 1094833334 0 0
  rw [qpow4_even68,fallbackPower_false_step04768]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 49/123; source exponent prefix 1125899904745472. -/
theorem fallbackPower_false_step04968 : qpow4 (limbs68 3 1 0 0) 1125899904745472 = limbs68 112579282 1960585631 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*562949952372736) = limbs68 112579282 1960585631 0 0
  rw [qpow4_even68,fallbackPower_false_step04868]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_false_step04268
#print axioms fallbackPower_false_step04368
#print axioms fallbackPower_false_step04468
#print axioms fallbackPower_false_step04568
#print axioms fallbackPower_false_step04668
#print axioms fallbackPower_false_step04768
#print axioms fallbackPower_false_step04868
#print axioms fallbackPower_false_step04968
/-- Binary cell 42/123; source exponent prefix 8796093005824. -/
theorem fallbackPower_true_step04268 : qpow4 (limbs68 4 1 2 0) 8796093005824 = limbs68 1745406587 2023153795 280619259 1903876951 := by
  change qpow4 (limbs68 4 1 2 0) (2*4398046502912) = limbs68 1745406587 2023153795 280619259 1903876951
  rw [qpow4_even68,fallbackPower_true_step04168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 43/123; source exponent prefix 17592186011648. -/
theorem fallbackPower_true_step04368 : qpow4 (limbs68 4 1 2 0) 17592186011648 = limbs68 496077420 381983755 2111293338 2009006217 := by
  change qpow4 (limbs68 4 1 2 0) (2*8796093005824) = limbs68 496077420 381983755 2111293338 2009006217
  rw [qpow4_even68,fallbackPower_true_step04268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 44/123; source exponent prefix 35184372023296. -/
theorem fallbackPower_true_step04468 : qpow4 (limbs68 4 1 2 0) 35184372023296 = limbs68 183555203 1628722066 1885854866 1722064657 := by
  change qpow4 (limbs68 4 1 2 0) (2*17592186011648) = limbs68 183555203 1628722066 1885854866 1722064657
  rw [qpow4_even68,fallbackPower_true_step04368]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 45/123; source exponent prefix 70368744046592. -/
theorem fallbackPower_true_step04568 : qpow4 (limbs68 4 1 2 0) 70368744046592 = limbs68 1354797595 824081698 1901081255 774523515 := by
  change qpow4 (limbs68 4 1 2 0) (2*35184372023296) = limbs68 1354797595 824081698 1901081255 774523515
  rw [qpow4_even68,fallbackPower_true_step04468]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 46/123; source exponent prefix 140737488093184. -/
theorem fallbackPower_true_step04668 : qpow4 (limbs68 4 1 2 0) 140737488093184 = limbs68 637969989 2012101114 200284170 1535095704 := by
  change qpow4 (limbs68 4 1 2 0) (2*70368744046592) = limbs68 637969989 2012101114 200284170 1535095704
  rw [qpow4_even68,fallbackPower_true_step04568]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 47/123; source exponent prefix 281474976186368. -/
theorem fallbackPower_true_step04768 : qpow4 (limbs68 4 1 2 0) 281474976186368 = limbs68 1984406034 770556657 1890532504 30902310 := by
  change qpow4 (limbs68 4 1 2 0) (2*140737488093184) = limbs68 1984406034 770556657 1890532504 30902310
  rw [qpow4_even68,fallbackPower_true_step04668]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 48/123; source exponent prefix 562949952372736. -/
theorem fallbackPower_true_step04868 : qpow4 (limbs68 4 1 2 0) 562949952372736 = limbs68 1811303199 1169926104 403687893 1328479510 := by
  change qpow4 (limbs68 4 1 2 0) (2*281474976186368) = limbs68 1811303199 1169926104 403687893 1328479510
  rw [qpow4_even68,fallbackPower_true_step04768]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 49/123; source exponent prefix 1125899904745472. -/
theorem fallbackPower_true_step04968 : qpow4 (limbs68 4 1 2 0) 1125899904745472 = limbs68 472259409 1610517474 1377832706 48597066 := by
  change qpow4 (limbs68 4 1 2 0) (2*562949952372736) = limbs68 472259409 1610517474 1377832706 48597066
  rw [qpow4_even68,fallbackPower_true_step04868]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_true_step04268
#print axioms fallbackPower_true_step04368
#print axioms fallbackPower_true_step04468
#print axioms fallbackPower_true_step04568
#print axioms fallbackPower_true_step04668
#print axioms fallbackPower_true_step04768
#print axioms fallbackPower_true_step04868
#print axioms fallbackPower_true_step04968
end PTOP.AspisPrivacyCertificate62
