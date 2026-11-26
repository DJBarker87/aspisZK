import AspisPrivacyCertificate63_68ah03

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Semantic
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Binary cell 26/123; source exponent prefix 134217727. -/
theorem fallbackPower_false_step02668 : qpow4 (limbs68 3 1 0 0) 134217727 = limbs68 2077825546 1549079691 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*67108863+1) = limbs68 2077825546 1549079691 0 0
  rw [qpow4_odd68,fallbackPower_false_step02568]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 27/123; source exponent prefix 268435455. -/
theorem fallbackPower_false_step02768 : qpow4 (limbs68 3 1 0 0) 268435455 = limbs68 695990000 810409541 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*134217727+1) = limbs68 695990000 810409541 0 0
  rw [qpow4_odd68,fallbackPower_false_step02668]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 28/123; source exponent prefix 536870911. -/
theorem fallbackPower_false_step02868 : qpow4 (limbs68 3 1 0 0) 536870911 = limbs68 802700273 1475091960 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*268435455+1) = limbs68 802700273 1475091960 0 0
  rw [qpow4_odd68,fallbackPower_false_step02768]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 29/123; source exponent prefix 1073741822. -/
theorem fallbackPower_false_step02968 : qpow4 (limbs68 3 1 0 0) 1073741822 = limbs68 863266212 1151021616 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*536870911) = limbs68 863266212 1151021616 0 0
  rw [qpow4_even68,fallbackPower_false_step02868]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 30/123; source exponent prefix 2147483644. -/
theorem fallbackPower_false_step03068 : qpow4 (limbs68 3 1 0 0) 2147483644 = limbs68 1022202216 790273982 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*1073741822) = limbs68 1022202216 790273982 0 0
  rw [qpow4_even68,fallbackPower_false_step02968]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 31/123; source exponent prefix 4294967288. -/
theorem fallbackPower_false_step03168 : qpow4 (limbs68 3 1 0 0) 4294967288 = limbs68 1049380769 1899681214 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*2147483644) = limbs68 1049380769 1899681214 0 0
  rw [qpow4_even68,fallbackPower_false_step03068]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 32/123; source exponent prefix 8589934576. -/
theorem fallbackPower_false_step03268 : qpow4 (limbs68 3 1 0 0) 8589934576 = limbs68 1509653742 1292462970 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*4294967288) = limbs68 1509653742 1292462970 0 0
  rw [qpow4_even68,fallbackPower_false_step03168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 33/123; source exponent prefix 17179869152. -/
theorem fallbackPower_false_step03368 : qpow4 (limbs68 3 1 0 0) 17179869152 = limbs68 618432759 1596839840 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*8589934576) = limbs68 618432759 1596839840 0 0
  rw [qpow4_even68,fallbackPower_false_step03268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_false_step02668
#print axioms fallbackPower_false_step02768
#print axioms fallbackPower_false_step02868
#print axioms fallbackPower_false_step02968
#print axioms fallbackPower_false_step03068
#print axioms fallbackPower_false_step03168
#print axioms fallbackPower_false_step03268
#print axioms fallbackPower_false_step03368
/-- Binary cell 26/123; source exponent prefix 134217727. -/
theorem fallbackPower_true_step02668 : qpow4 (limbs68 4 1 2 0) 134217727 = limbs68 564971901 1945096545 1540001621 1389840483 := by
  change qpow4 (limbs68 4 1 2 0) (2*67108863+1) = limbs68 564971901 1945096545 1540001621 1389840483
  rw [qpow4_odd68,fallbackPower_true_step02568]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 27/123; source exponent prefix 268435455. -/
theorem fallbackPower_true_step02768 : qpow4 (limbs68 4 1 2 0) 268435455 = limbs68 368008214 320599036 792422652 1966986907 := by
  change qpow4 (limbs68 4 1 2 0) (2*134217727+1) = limbs68 368008214 320599036 792422652 1966986907
  rw [qpow4_odd68,fallbackPower_true_step02668]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 28/123; source exponent prefix 536870911. -/
theorem fallbackPower_true_step02868 : qpow4 (limbs68 4 1 2 0) 536870911 = limbs68 1852334573 552298127 1689523803 1901094982 := by
  change qpow4 (limbs68 4 1 2 0) (2*268435455+1) = limbs68 1852334573 552298127 1689523803 1901094982
  rw [qpow4_odd68,fallbackPower_true_step02768]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 29/123; source exponent prefix 1073741822. -/
theorem fallbackPower_true_step02968 : qpow4 (limbs68 4 1 2 0) 1073741822 = limbs68 1150349855 1724964782 609410170 1679888474 := by
  change qpow4 (limbs68 4 1 2 0) (2*536870911) = limbs68 1150349855 1724964782 609410170 1679888474
  rw [qpow4_even68,fallbackPower_true_step02868]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 30/123; source exponent prefix 2147483644. -/
theorem fallbackPower_true_step03068 : qpow4 (limbs68 4 1 2 0) 2147483644 = limbs68 1698906979 1532795742 1384634839 1489822169 := by
  change qpow4 (limbs68 4 1 2 0) (2*1073741822) = limbs68 1698906979 1532795742 1384634839 1489822169
  rw [qpow4_even68,fallbackPower_true_step02968]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 31/123; source exponent prefix 4294967288. -/
theorem fallbackPower_true_step03168 : qpow4 (limbs68 4 1 2 0) 4294967288 = limbs68 125661727 1210493709 931772059 1789646211 := by
  change qpow4 (limbs68 4 1 2 0) (2*2147483644) = limbs68 125661727 1210493709 931772059 1789646211
  rw [qpow4_even68,fallbackPower_true_step03068]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 32/123; source exponent prefix 8589934576. -/
theorem fallbackPower_true_step03268 : qpow4 (limbs68 4 1 2 0) 8589934576 = limbs68 1021034311 1845599807 2114174177 1522555975 := by
  change qpow4 (limbs68 4 1 2 0) (2*4294967288) = limbs68 1021034311 1845599807 2114174177 1522555975
  rw [qpow4_even68,fallbackPower_true_step03168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 33/123; source exponent prefix 17179869152. -/
theorem fallbackPower_true_step03368 : qpow4 (limbs68 4 1 2 0) 17179869152 = limbs68 966860235 1946934643 496285784 830693474 := by
  change qpow4 (limbs68 4 1 2 0) (2*8589934576) = limbs68 966860235 1946934643 496285784 830693474
  rw [qpow4_even68,fallbackPower_true_step03268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_true_step02668
#print axioms fallbackPower_true_step02768
#print axioms fallbackPower_true_step02868
#print axioms fallbackPower_true_step02968
#print axioms fallbackPower_true_step03068
#print axioms fallbackPower_true_step03168
#print axioms fallbackPower_true_step03268
#print axioms fallbackPower_true_step03368
end PTOP.AspisPrivacyCertificate62
