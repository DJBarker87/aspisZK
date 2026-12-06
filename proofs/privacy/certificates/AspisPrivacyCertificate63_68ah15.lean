import AspisPrivacyCertificate63_68ah14

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Semantic
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Binary cell 114/123; source exponent prefix 41538374790907368626950898964234239. -/
theorem fallbackPower_false_step11468 : qpow4 (limbs68 3 1 0 0) 41538374790907368626950898964234239 = limbs68 1223159572 1692445003 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*20769187395453684313475449482117119+1) = limbs68 1223159572 1692445003 0 0
  rw [qpow4_odd68,fallbackPower_false_step11368]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 115/123; source exponent prefix 83076749581814737253901797928468479. -/
theorem fallbackPower_false_step11568 : qpow4 (limbs68 3 1 0 0) 83076749581814737253901797928468479 = limbs68 85451781 1520085933 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*41538374790907368626950898964234239+1) = limbs68 85451781 1520085933 0 0
  rw [qpow4_odd68,fallbackPower_false_step11468]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 116/123; source exponent prefix 166153499163629474507803595856936959. -/
theorem fallbackPower_false_step11668 : qpow4 (limbs68 3 1 0 0) 166153499163629474507803595856936959 = limbs68 172043485 489965778 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*83076749581814737253901797928468479+1) = limbs68 172043485 489965778 0 0
  rw [qpow4_odd68,fallbackPower_false_step11568]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 117/123; source exponent prefix 332306998327258949015607191713873919. -/
theorem fallbackPower_false_step11768 : qpow4 (limbs68 3 1 0 0) 332306998327258949015607191713873919 = limbs68 604604814 907538163 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*166153499163629474507803595856936959+1) = limbs68 604604814 907538163 0 0
  rw [qpow4_odd68,fallbackPower_false_step11668]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 118/123; source exponent prefix 664613996654517898031214383427747839. -/
theorem fallbackPower_false_step11868 : qpow4 (limbs68 3 1 0 0) 664613996654517898031214383427747839 = limbs68 798652080 839240947 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*332306998327258949015607191713873919+1) = limbs68 798652080 839240947 0 0
  rw [qpow4_odd68,fallbackPower_false_step11768]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 119/123; source exponent prefix 1329227993309035796062428766855495679. -/
theorem fallbackPower_false_step11968 : qpow4 (limbs68 3 1 0 0) 1329227993309035796062428766855495679 = limbs68 429503283 1288477081 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*664613996654517898031214383427747839+1) = limbs68 429503283 1288477081 0 0
  rw [qpow4_odd68,fallbackPower_false_step11868]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 120/123; source exponent prefix 2658455986618071592124857533710991359. -/
theorem fallbackPower_false_step12068 : qpow4 (limbs68 3 1 0 0) 2658455986618071592124857533710991359 = limbs68 644245094 1932735282 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*1329227993309035796062428766855495679+1) = limbs68 644245094 1932735282 0 0
  rw [qpow4_odd68,fallbackPower_false_step11968]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 121/123; source exponent prefix 5316911973236143184249715067421982719. -/
theorem fallbackPower_false_step12168 : qpow4 (limbs68 3 1 0 0) 5316911973236143184249715067421982719 = limbs68 1932735282 1503238553 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*2658455986618071592124857533710991359+1) = limbs68 1932735282 1503238553 0 0
  rw [qpow4_odd68,fallbackPower_false_step12068]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_false_step11468
#print axioms fallbackPower_false_step11568
#print axioms fallbackPower_false_step11668
#print axioms fallbackPower_false_step11768
#print axioms fallbackPower_false_step11868
#print axioms fallbackPower_false_step11968
#print axioms fallbackPower_false_step12068
#print axioms fallbackPower_false_step12168
/-- Binary cell 114/123; source exponent prefix 41538374790907368626950898964234239. -/
theorem fallbackPower_true_step11468 : qpow4 (limbs68 4 1 2 0) 41538374790907368626950898964234239 = limbs68 782815351 825444318 292440614 587909511 := by
  change qpow4 (limbs68 4 1 2 0) (2*20769187395453684313475449482117119+1) = limbs68 782815351 825444318 292440614 587909511
  rw [qpow4_odd68,fallbackPower_true_step11368]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 115/123; source exponent prefix 83076749581814737253901797928468479. -/
theorem fallbackPower_true_step11568 : qpow4 (limbs68 4 1 2 0) 83076749581814737253901797928468479 = limbs68 1971678214 1191415246 1837403981 555554117 := by
  change qpow4 (limbs68 4 1 2 0) (2*41538374790907368626950898964234239+1) = limbs68 1971678214 1191415246 1837403981 555554117
  rw [qpow4_odd68,fallbackPower_true_step11468]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 116/123; source exponent prefix 166153499163629474507803595856936959. -/
theorem fallbackPower_true_step11668 : qpow4 (limbs68 4 1 2 0) 166153499163629474507803595856936959 = limbs68 1786053319 575209747 1365638800 444727250 := by
  change qpow4 (limbs68 4 1 2 0) (2*83076749581814737253901797928468479+1) = limbs68 1786053319 575209747 1365638800 444727250
  rw [qpow4_odd68,fallbackPower_true_step11568]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 117/123; source exponent prefix 332306998327258949015607191713873919. -/
theorem fallbackPower_true_step11768 : qpow4 (limbs68 4 1 2 0) 332306998327258949015607191713873919 = limbs68 1165540443 913072645 1870541418 1223311970 := by
  change qpow4 (limbs68 4 1 2 0) (2*166153499163629474507803595856936959+1) = limbs68 1165540443 913072645 1870541418 1223311970
  rw [qpow4_odd68,fallbackPower_true_step11668]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 118/123; source exponent prefix 664613996654517898031214383427747839. -/
theorem fallbackPower_true_step11868 : qpow4 (limbs68 4 1 2 0) 664613996654517898031214383427747839 = limbs68 1782129689 84373451 162004986 2064795675 := by
  change qpow4 (limbs68 4 1 2 0) (2*332306998327258949015607191713873919+1) = limbs68 1782129689 84373451 162004986 2064795675
  rw [qpow4_odd68,fallbackPower_true_step11768]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 119/123; source exponent prefix 1329227993309035796062428766855495679. -/
theorem fallbackPower_true_step11968 : qpow4 (limbs68 4 1 2 0) 1329227993309035796062428766855495679 = limbs68 895543007 2051528536 853082508 908448752 := by
  change qpow4 (limbs68 4 1 2 0) (2*664613996654517898031214383427747839+1) = limbs68 895543007 2051528536 853082508 908448752
  rw [qpow4_odd68,fallbackPower_true_step11868]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 120/123; source exponent prefix 2658455986618071592124857533710991359. -/
theorem fallbackPower_true_step12068 : qpow4 (limbs68 4 1 2 0) 2658455986618071592124857533710991359 = limbs68 1552784273 33058879 528614384 925058788 := by
  change qpow4 (limbs68 4 1 2 0) (2*1329227993309035796062428766855495679+1) = limbs68 1552784273 33058879 528614384 925058788
  rw [qpow4_odd68,fallbackPower_true_step11968]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 121/123; source exponent prefix 5316911973236143184249715067421982719. -/
theorem fallbackPower_true_step12168 : qpow4 (limbs68 4 1 2 0) 5316911973236143184249715067421982719 = limbs68 2048369017 363420309 1519757658 1585834078 := by
  change qpow4 (limbs68 4 1 2 0) (2*2658455986618071592124857533710991359+1) = limbs68 2048369017 363420309 1519757658 1585834078
  rw [qpow4_odd68,fallbackPower_true_step12068]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_true_step11468
#print axioms fallbackPower_true_step11568
#print axioms fallbackPower_true_step11668
#print axioms fallbackPower_true_step11768
#print axioms fallbackPower_true_step11868
#print axioms fallbackPower_true_step11968
#print axioms fallbackPower_true_step12068
#print axioms fallbackPower_true_step12168
end PTOP.AspisPrivacyCertificate62
