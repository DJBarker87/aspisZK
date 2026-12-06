import AspisPrivacyCertificate63_68ah08

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Semantic
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Binary cell 66/123; source exponent prefix 147573952314798506175. -/
theorem fallbackPower_false_step06668 : qpow4 (limbs68 3 1 0 0) 147573952314798506175 = limbs68 2010037816 1815691359 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*73786976157399253087+1) = limbs68 2010037816 1815691359 0 0
  rw [qpow4_odd68,fallbackPower_false_step06568]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 67/123; source exponent prefix 295147904629597012351. -/
theorem fallbackPower_false_step06768 : qpow4 (limbs68 3 1 0 0) 295147904629597012351 = limbs68 1254122480 266091511 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*147573952314798506175+1) = limbs68 1254122480 266091511 0 0
  rw [qpow4_odd68,fallbackPower_false_step06668]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 68/123; source exponent prefix 590295809259194024703. -/
theorem fallbackPower_false_step06868 : qpow4 (limbs68 3 1 0 0) 590295809259194024703 = limbs68 1409864024 354916406 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*295147904629597012351+1) = limbs68 1409864024 354916406 0 0
  rw [qpow4_odd68,fallbackPower_false_step06768]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 69/123; source exponent prefix 1180591618518388049407. -/
theorem fallbackPower_false_step06968 : qpow4 (limbs68 3 1 0 0) 1180591618518388049407 = limbs68 391368978 1612727599 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*590295809259194024703+1) = limbs68 391368978 1612727599 0 0
  rw [qpow4_odd68,fallbackPower_false_step06868]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 70/123; source exponent prefix 2361183237036776098815. -/
theorem fallbackPower_false_step07068 : qpow4 (limbs68 3 1 0 0) 2361183237036776098815 = limbs68 454283491 185846980 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*1180591618518388049407+1) = limbs68 454283491 185846980 0 0
  rw [qpow4_odd68,fallbackPower_false_step06968]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 71/123; source exponent prefix 4722366474073552197631. -/
theorem fallbackPower_false_step07168 : qpow4 (limbs68 3 1 0 0) 4722366474073552197631 = limbs68 41127030 1827793969 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*2361183237036776098815+1) = limbs68 41127030 1827793969 0 0
  rw [qpow4_odd68,fallbackPower_false_step07068]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 72/123; source exponent prefix 9444732948147104395263. -/
theorem fallbackPower_false_step07268 : qpow4 (limbs68 3 1 0 0) 9444732948147104395263 = limbs68 925044563 618898681 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*4722366474073552197631+1) = limbs68 925044563 618898681 0 0
  rw [qpow4_odd68,fallbackPower_false_step07168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 73/123; source exponent prefix 18889465896294208790527. -/
theorem fallbackPower_false_step07368 : qpow4 (limbs68 3 1 0 0) 18889465896294208790527 = limbs68 1538272497 1564827524 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*9444732948147104395263+1) = limbs68 1538272497 1564827524 0 0
  rw [qpow4_odd68,fallbackPower_false_step07268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_false_step06668
#print axioms fallbackPower_false_step06768
#print axioms fallbackPower_false_step06868
#print axioms fallbackPower_false_step06968
#print axioms fallbackPower_false_step07068
#print axioms fallbackPower_false_step07168
#print axioms fallbackPower_false_step07268
#print axioms fallbackPower_false_step07368
/-- Binary cell 66/123; source exponent prefix 147573952314798506175. -/
theorem fallbackPower_true_step06668 : qpow4 (limbs68 4 1 2 0) 147573952314798506175 = limbs68 1673806374 1422667266 864390118 1876468051 := by
  change qpow4 (limbs68 4 1 2 0) (2*73786976157399253087+1) = limbs68 1673806374 1422667266 864390118 1876468051
  rw [qpow4_odd68,fallbackPower_true_step06568]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 67/123; source exponent prefix 295147904629597012351. -/
theorem fallbackPower_true_step06768 : qpow4 (limbs68 4 1 2 0) 295147904629597012351 = limbs68 272652444 43226490 1609028105 914177721 := by
  change qpow4 (limbs68 4 1 2 0) (2*147573952314798506175+1) = limbs68 272652444 43226490 1609028105 914177721
  rw [qpow4_odd68,fallbackPower_true_step06668]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 68/123; source exponent prefix 590295809259194024703. -/
theorem fallbackPower_true_step06868 : qpow4 (limbs68 4 1 2 0) 590295809259194024703 = limbs68 1331290922 515123322 1612823112 1100833417 := by
  change qpow4 (limbs68 4 1 2 0) (2*295147904629597012351+1) = limbs68 1331290922 515123322 1612823112 1100833417
  rw [qpow4_odd68,fallbackPower_true_step06768]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 69/123; source exponent prefix 1180591618518388049407. -/
theorem fallbackPower_true_step06968 : qpow4 (limbs68 4 1 2 0) 1180591618518388049407 = limbs68 565777974 362427402 590384957 1107626724 := by
  change qpow4 (limbs68 4 1 2 0) (2*590295809259194024703+1) = limbs68 565777974 362427402 590384957 1107626724
  rw [qpow4_odd68,fallbackPower_true_step06868]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 70/123; source exponent prefix 2361183237036776098815. -/
theorem fallbackPower_true_step07068 : qpow4 (limbs68 4 1 2 0) 2361183237036776098815 = limbs68 1370995245 1497337928 1234403514 2086661589 := by
  change qpow4 (limbs68 4 1 2 0) (2*1180591618518388049407+1) = limbs68 1370995245 1497337928 1234403514 2086661589
  rw [qpow4_odd68,fallbackPower_true_step06968]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 71/123; source exponent prefix 4722366474073552197631. -/
theorem fallbackPower_true_step07168 : qpow4 (limbs68 4 1 2 0) 4722366474073552197631 = limbs68 1572181983 286744452 1249331551 569507170 := by
  change qpow4 (limbs68 4 1 2 0) (2*2361183237036776098815+1) = limbs68 1572181983 286744452 1249331551 569507170
  rw [qpow4_odd68,fallbackPower_true_step07068]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 72/123; source exponent prefix 9444732948147104395263. -/
theorem fallbackPower_true_step07268 : qpow4 (limbs68 4 1 2 0) 9444732948147104395263 = limbs68 1680559597 2040998367 1869658226 1040962007 := by
  change qpow4 (limbs68 4 1 2 0) (2*4722366474073552197631+1) = limbs68 1680559597 2040998367 1869658226 1040962007
  rw [qpow4_odd68,fallbackPower_true_step07168]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 73/123; source exponent prefix 18889465896294208790527. -/
theorem fallbackPower_true_step07368 : qpow4 (limbs68 4 1 2 0) 18889465896294208790527 = limbs68 814301486 663640269 292313683 1067645561 := by
  change qpow4 (limbs68 4 1 2 0) (2*9444732948147104395263+1) = limbs68 814301486 663640269 292313683 1067645561
  rw [qpow4_odd68,fallbackPower_true_step07268]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_true_step06668
#print axioms fallbackPower_true_step06768
#print axioms fallbackPower_true_step06868
#print axioms fallbackPower_true_step06968
#print axioms fallbackPower_true_step07068
#print axioms fallbackPower_true_step07168
#print axioms fallbackPower_true_step07268
#print axioms fallbackPower_true_step07368
end PTOP.AspisPrivacyCertificate62
