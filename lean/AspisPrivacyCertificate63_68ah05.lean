import AspisPrivacyCertificate63_68ah04

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Semantic
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Binary cell 34/123; source exponent prefix 34359738304. -/
theorem fallbackPower_false_step03468 : qpow4 (limbs68 3 1 0 0) 34359738304 = limbs68 701015766 828496208 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*17179869152) = limbs68 701015766 828496208 0 0
  rw [qpow4_even68,fallbackPower_false_step03368]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 35/123; source exponent prefix 68719476608. -/
theorem fallbackPower_false_step03568 : qpow4 (limbs68 3 1 0 0) 68719476608 = limbs68 446173729 1118344057 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*34359738304) = limbs68 446173729 1118344057 0 0
  rw [qpow4_even68,fallbackPower_false_step03468]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 36/123; source exponent prefix 137438953216. -/
theorem fallbackPower_false_step03668 : qpow4 (limbs68 3 1 0 0) 137438953216 = limbs68 1468284671 865462363 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*68719476608) = limbs68 1468284671 865462363 0 0
  rw [qpow4_even68,fallbackPower_false_step03568]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 37/123; source exponent prefix 274877906432. -/
theorem fallbackPower_false_step03768 : qpow4 (limbs68 3 1 0 0) 274877906432 = limbs68 1890687795 529750300 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*137438953216) = limbs68 1890687795 529750300 0 0
  rw [qpow4_even68,fallbackPower_false_step03668]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 38/123; source exponent prefix 549755812864. -/
theorem fallbackPower_false_step03868 : qpow4 (limbs68 3 1 0 0) 549755812864 = limbs68 954076762 1928258861 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*274877906432) = limbs68 954076762 1928258861 0 0
  rw [qpow4_even68,fallbackPower_false_step03768]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 39/123; source exponent prefix 1099511625728. -/
theorem fallbackPower_false_step03968 : qpow4 (limbs68 3 1 0 0) 1099511625728 = limbs68 1981871468 20307613 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*549755812864) = limbs68 1981871468 20307613 0 0
  rw [qpow4_even68,fallbackPower_false_step03868]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 40/123; source exponent prefix 2199023251456. -/
theorem fallbackPower_false_step04068 : qpow4 (limbs68 3 1 0 0) 2199023251456 = limbs68 447944733 117983357 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*1099511625728) = limbs68 447944733 117983357 0 0
  rw [qpow4_even68,fallbackPower_false_step03968]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 41/123; source exponent prefix 4398046502912. -/
theorem fallbackPower_false_step04168 : qpow4 (limbs68 3 1 0 0) 4398046502912 = limbs68 833337898 1798629269 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*2199023251456) = limbs68 833337898 1798629269 0 0
  rw [qpow4_even68,fallbackPower_false_step04068]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_false_step03468
#print axioms fallbackPower_false_step03568
#print axioms fallbackPower_false_step03668
#print axioms fallbackPower_false_step03768
#print axioms fallbackPower_false_step03868
#print axioms fallbackPower_false_step03968
#print axioms fallbackPower_false_step04068
#print axioms fallbackPower_false_step04168
/-- Binary cell 34/123; source exponent prefix 34359738304. -/
theorem fallbackPower_true_step03468 : qpow4 (limbs68 4 1 2 0) 34359738304 = limbs68 1983300490 1742558938 38674174 2099466216 := by
  change qpow4 (limbs68 4 1 2 0) (2*17179869152) = limbs68 1983300490 1742558938 38674174 2099466216
  rw [qpow4_even68,fallbackPower_true_step03368]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 35/123; source exponent prefix 68719476608. -/
theorem fallbackPower_true_step03568 : qpow4 (limbs68 4 1 2 0) 68719476608 = limbs68 1000678625 1207659744 1935723636 117106931 := by
  change qpow4 (limbs68 4 1 2 0) (2*34359738304) = limbs68 1000678625 1207659744 1935723636 117106931
  rw [qpow4_even68,fallbackPower_true_step03468]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 36/123; source exponent prefix 137438953216. -/
theorem fallbackPower_true_step03668 : qpow4 (limbs68 4 1 2 0) 137438953216 = limbs68 1313193552 414451593 1891008727 58029703 := by
  change qpow4 (limbs68 4 1 2 0) (2*68719476608) = limbs68 1313193552 414451593 1891008727 58029703
  rw [qpow4_even68,fallbackPower_true_step03568]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 37/123; source exponent prefix 274877906432. -/
theorem fallbackPower_true_step03768 : qpow4 (limbs68 4 1 2 0) 274877906432 = limbs68 1305352151 2062605934 1001186718 2056686783 := by
  change qpow4 (limbs68 4 1 2 0) (2*137438953216) = limbs68 1305352151 2062605934 1001186718 2056686783
  rw [qpow4_even68,fallbackPower_true_step03668]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 38/123; source exponent prefix 549755812864. -/
theorem fallbackPower_true_step03868 : qpow4 (limbs68 4 1 2 0) 549755812864 = limbs68 407418962 464984118 1499967317 776742825 := by
  change qpow4 (limbs68 4 1 2 0) (2*274877906432) = limbs68 407418962 464984118 1499967317 776742825
  rw [qpow4_even68,fallbackPower_true_step03768]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 39/123; source exponent prefix 1099511625728. -/
theorem fallbackPower_true_step03968 : qpow4 (limbs68 4 1 2 0) 1099511625728 = limbs68 333490616 1469833646 1190656777 457764422 := by
  change qpow4 (limbs68 4 1 2 0) (2*549755812864) = limbs68 333490616 1469833646 1190656777 457764422
  rw [qpow4_even68,fallbackPower_true_step03868]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 40/123; source exponent prefix 2199023251456. -/
theorem fallbackPower_true_step04068 : qpow4 (limbs68 4 1 2 0) 2199023251456 = limbs68 572418109 622039854 496824753 1188259147 := by
  change qpow4 (limbs68 4 1 2 0) (2*1099511625728) = limbs68 572418109 622039854 496824753 1188259147
  rw [qpow4_even68,fallbackPower_true_step03968]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 41/123; source exponent prefix 4398046502912. -/
theorem fallbackPower_true_step04168 : qpow4 (limbs68 4 1 2 0) 4398046502912 = limbs68 1512268111 868010707 1073350502 1338447368 := by
  change qpow4 (limbs68 4 1 2 0) (2*2199023251456) = limbs68 1512268111 868010707 1073350502 1338447368
  rw [qpow4_even68,fallbackPower_true_step04068]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_true_step03468
#print axioms fallbackPower_true_step03568
#print axioms fallbackPower_true_step03668
#print axioms fallbackPower_true_step03768
#print axioms fallbackPower_true_step03868
#print axioms fallbackPower_true_step03968
#print axioms fallbackPower_true_step04068
#print axioms fallbackPower_true_step04168
end PTOP.AspisPrivacyCertificate62
