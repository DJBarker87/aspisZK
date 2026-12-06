import AspisPrivacyCertificate63_68ah01

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Semantic
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Binary cell 10/123; source exponent prefix 2047. -/
theorem fallbackPower_false_step01068 : qpow4 (limbs68 3 1 0 0) 2047 = limbs68 2058661476 1095516992 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*1023+1) = limbs68 2058661476 1095516992 0 0
  rw [qpow4_odd68,fallbackPower_false_step00968]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 11/123; source exponent prefix 4095. -/
theorem fallbackPower_false_step01168 : qpow4 (limbs68 3 1 0 0) 4095 = limbs68 1242083275 312940710 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*2047+1) = limbs68 1242083275 312940710 0 0
  rw [qpow4_odd68,fallbackPower_false_step01068]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 12/123; source exponent prefix 8191. -/
theorem fallbackPower_false_step01268 : qpow4 (limbs68 3 1 0 0) 8191 = limbs68 1124183670 1485121991 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*4095+1) = limbs68 1124183670 1485121991 0 0
  rw [qpow4_odd68,fallbackPower_false_step01168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 13/123; source exponent prefix 16383. -/
theorem fallbackPower_false_step01368 : qpow4 (limbs68 3 1 0 0) 16383 = limbs68 1081567889 728738842 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*8191+1) = limbs68 1081567889 728738842 0 0
  rw [qpow4_odd68,fallbackPower_false_step01268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 14/123; source exponent prefix 32767. -/
theorem fallbackPower_false_step01468 : qpow4 (limbs68 3 1 0 0) 32767 = limbs68 1291745201 1937736952 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*16383+1) = limbs68 1291745201 1937736952 0 0
  rw [qpow4_odd68,fallbackPower_false_step01368]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 15/123; source exponent prefix 65535. -/
theorem fallbackPower_false_step01568 : qpow4 (limbs68 3 1 0 0) 65535 = limbs68 1467384730 1463755517 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*32767+1) = limbs68 1467384730 1463755517 0 0
  rw [qpow4_odd68,fallbackPower_false_step01468]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 16/123; source exponent prefix 131071. -/
theorem fallbackPower_false_step01668 : qpow4 (limbs68 3 1 0 0) 131071 = limbs68 1738061776 1532075476 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*65535+1) = limbs68 1738061776 1532075476 0 0
  rw [qpow4_odd68,fallbackPower_false_step01568]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 17/123; source exponent prefix 262143. -/
theorem fallbackPower_false_step01768 : qpow4 (limbs68 3 1 0 0) 262143 = limbs68 550492782 1203504866 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*131071+1) = limbs68 550492782 1203504866 0 0
  rw [qpow4_odd68,fallbackPower_false_step01668]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_false_step01068
#print axioms fallbackPower_false_step01168
#print axioms fallbackPower_false_step01268
#print axioms fallbackPower_false_step01368
#print axioms fallbackPower_false_step01468
#print axioms fallbackPower_false_step01568
#print axioms fallbackPower_false_step01668
#print axioms fallbackPower_false_step01768
/-- Binary cell 10/123; source exponent prefix 2047. -/
theorem fallbackPower_true_step01068 : qpow4 (limbs68 4 1 2 0) 2047 = limbs68 556753668 695419351 662153434 401854306 := by
  change qpow4 (limbs68 4 1 2 0) (2*1023+1) = limbs68 556753668 695419351 662153434 401854306
  rw [qpow4_odd68,fallbackPower_true_step00968]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 11/123; source exponent prefix 4095. -/
theorem fallbackPower_true_step01168 : qpow4 (limbs68 4 1 2 0) 4095 = limbs68 1594115131 1328435127 1997201111 1028288220 := by
  change qpow4 (limbs68 4 1 2 0) (2*2047+1) = limbs68 1594115131 1328435127 1997201111 1028288220
  rw [qpow4_odd68,fallbackPower_true_step01068]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 12/123; source exponent prefix 8191. -/
theorem fallbackPower_true_step01268 : qpow4 (limbs68 4 1 2 0) 8191 = limbs68 230831316 2129527142 1250893963 1940400307 := by
  change qpow4 (limbs68 4 1 2 0) (2*4095+1) = limbs68 230831316 2129527142 1250893963 1940400307
  rw [qpow4_odd68,fallbackPower_true_step01168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 13/123; source exponent prefix 16383. -/
theorem fallbackPower_true_step01368 : qpow4 (limbs68 4 1 2 0) 16383 = limbs68 2109161263 1026249238 1057784688 1862141163 := by
  change qpow4 (limbs68 4 1 2 0) (2*8191+1) = limbs68 2109161263 1026249238 1057784688 1862141163
  rw [qpow4_odd68,fallbackPower_true_step01268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 14/123; source exponent prefix 32767. -/
theorem fallbackPower_true_step01468 : qpow4 (limbs68 4 1 2 0) 32767 = limbs68 264135802 1551997559 1183334347 241929823 := by
  change qpow4 (limbs68 4 1 2 0) (2*16383+1) = limbs68 264135802 1551997559 1183334347 241929823
  rw [qpow4_odd68,fallbackPower_true_step01368]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 15/123; source exponent prefix 65535. -/
theorem fallbackPower_true_step01568 : qpow4 (limbs68 4 1 2 0) 65535 = limbs68 1754886846 548605628 1891088680 1596078636 := by
  change qpow4 (limbs68 4 1 2 0) (2*32767+1) = limbs68 1754886846 548605628 1891088680 1596078636
  rw [qpow4_odd68,fallbackPower_true_step01468]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 16/123; source exponent prefix 131071. -/
theorem fallbackPower_true_step01668 : qpow4 (limbs68 4 1 2 0) 131071 = limbs68 1800866562 207121978 261318372 716603261 := by
  change qpow4 (limbs68 4 1 2 0) (2*65535+1) = limbs68 1800866562 207121978 261318372 716603261
  rw [qpow4_odd68,fallbackPower_true_step01568]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 17/123; source exponent prefix 262143. -/
theorem fallbackPower_true_step01768 : qpow4 (limbs68 4 1 2 0) 262143 = limbs68 912539725 744345945 2109293181 1693869250 := by
  change qpow4 (limbs68 4 1 2 0) (2*131071+1) = limbs68 912539725 744345945 2109293181 1693869250
  rw [qpow4_odd68,fallbackPower_true_step01668]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_true_step01068
#print axioms fallbackPower_true_step01168
#print axioms fallbackPower_true_step01268
#print axioms fallbackPower_true_step01368
#print axioms fallbackPower_true_step01468
#print axioms fallbackPower_true_step01568
#print axioms fallbackPower_true_step01668
#print axioms fallbackPower_true_step01768
end PTOP.AspisPrivacyCertificate62
