import AspisPrivacyCertificate63_68ah09

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Semantic
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Binary cell 74/123; source exponent prefix 37778931792588417581055. -/
theorem fallbackPower_false_step07468 : qpow4 (limbs68 3 1 0 0) 37778931792588417581055 = limbs68 838491084 401001641 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*18889465896294208790527+1) = limbs68 838491084 401001641 0 0
  rw [qpow4_odd68,fallbackPower_false_step07368]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 75/123; source exponent prefix 75557863585176835162111. -/
theorem fallbackPower_false_step07568 : qpow4 (limbs68 3 1 0 0) 75557863585176835162111 = limbs68 1195717600 1432060132 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*37778931792588417581055+1) = limbs68 1195717600 1432060132 0 0
  rw [qpow4_odd68,fallbackPower_false_step07468]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 76/123; source exponent prefix 151115727170353670324223. -/
theorem fallbackPower_false_step07668 : qpow4 (limbs68 3 1 0 0) 151115727170353670324223 = limbs68 128572437 1533017290 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*75557863585176835162111+1) = limbs68 128572437 1533017290 0 0
  rw [qpow4_odd68,fallbackPower_false_step07568]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 77/123; source exponent prefix 302231454340707340648447. -/
theorem fallbackPower_false_step07768 : qpow4 (limbs68 3 1 0 0) 302231454340707340648447 = limbs68 905693365 2017296849 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*151115727170353670324223+1) = limbs68 905693365 2017296849 0 0
  rw [qpow4_odd68,fallbackPower_false_step07668]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 78/123; source exponent prefix 604462908681414681296895. -/
theorem fallbackPower_false_step07868 : qpow4 (limbs68 3 1 0 0) 604462908681414681296895 = limbs68 150073407 467817961 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*302231454340707340648447+1) = limbs68 150073407 467817961 0 0
  rw [qpow4_odd68,fallbackPower_false_step07768]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 79/123; source exponent prefix 1208925817362829362593791. -/
theorem fallbackPower_false_step07968 : qpow4 (limbs68 3 1 0 0) 1208925817362829362593791 = limbs68 572979336 2107715958 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*604462908681414681296895+1) = limbs68 572979336 2107715958 0 0
  rw [qpow4_odd68,fallbackPower_false_step07868]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 80/123; source exponent prefix 2417851634725658725187583. -/
theorem fallbackPower_false_step08068 : qpow4 (limbs68 3 1 0 0) 2417851634725658725187583 = limbs68 759841599 721318864 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*1208925817362829362593791+1) = limbs68 759841599 721318864 0 0
  rw [qpow4_odd68,fallbackPower_false_step07968]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 81/123; source exponent prefix 4835703269451317450375167. -/
theorem fallbackPower_false_step08168 : qpow4 (limbs68 3 1 0 0) 4835703269451317450375167 = limbs68 1896618478 2048980125 0 0 := by
  change qpow4 (limbs68 3 1 0 0) (2*2417851634725658725187583+1) = limbs68 1896618478 2048980125 0 0
  rw [qpow4_odd68,fallbackPower_false_step08068]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_false_step07468
#print axioms fallbackPower_false_step07568
#print axioms fallbackPower_false_step07668
#print axioms fallbackPower_false_step07768
#print axioms fallbackPower_false_step07868
#print axioms fallbackPower_false_step07968
#print axioms fallbackPower_false_step08068
#print axioms fallbackPower_false_step08168
/-- Binary cell 74/123; source exponent prefix 37778931792588417581055. -/
theorem fallbackPower_true_step07468 : qpow4 (limbs68 4 1 2 0) 37778931792588417581055 = limbs68 1266067668 1135522297 757180780 2099619795 := by
  change qpow4 (limbs68 4 1 2 0) (2*18889465896294208790527+1) = limbs68 1266067668 1135522297 757180780 2099619795
  rw [qpow4_odd68,fallbackPower_true_step07368]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 75/123; source exponent prefix 75557863585176835162111. -/
theorem fallbackPower_true_step07568 : qpow4 (limbs68 4 1 2 0) 75557863585176835162111 = limbs68 904599250 1784050536 422039123 101659246 := by
  change qpow4 (limbs68 4 1 2 0) (2*37778931792588417581055+1) = limbs68 904599250 1784050536 422039123 101659246
  rw [qpow4_odd68,fallbackPower_true_step07468]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 76/123; source exponent prefix 151115727170353670324223. -/
theorem fallbackPower_true_step07668 : qpow4 (limbs68 4 1 2 0) 151115727170353670324223 = limbs68 157681154 2060541261 752317564 2001426767 := by
  change qpow4 (limbs68 4 1 2 0) (2*75557863585176835162111+1) = limbs68 157681154 2060541261 752317564 2001426767
  rw [qpow4_odd68,fallbackPower_true_step07568]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 77/123; source exponent prefix 302231454340707340648447. -/
theorem fallbackPower_true_step07768 : qpow4 (limbs68 4 1 2 0) 302231454340707340648447 = limbs68 1523677078 2101263172 1518281490 2116189884 := by
  change qpow4 (limbs68 4 1 2 0) (2*151115727170353670324223+1) = limbs68 1523677078 2101263172 1518281490 2116189884
  rw [qpow4_odd68,fallbackPower_true_step07668]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 78/123; source exponent prefix 604462908681414681296895. -/
theorem fallbackPower_true_step07868 : qpow4 (limbs68 4 1 2 0) 604462908681414681296895 = limbs68 913678117 2017256630 481294936 1658734881 := by
  change qpow4 (limbs68 4 1 2 0) (2*302231454340707340648447+1) = limbs68 913678117 2017256630 481294936 1658734881
  rw [qpow4_odd68,fallbackPower_true_step07768]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 79/123; source exponent prefix 1208925817362829362593791. -/
theorem fallbackPower_true_step07968 : qpow4 (limbs68 4 1 2 0) 1208925817362829362593791 = limbs68 589754843 2044058950 1454388927 789938558 := by
  change qpow4 (limbs68 4 1 2 0) (2*604462908681414681296895+1) = limbs68 589754843 2044058950 1454388927 789938558
  rw [qpow4_odd68,fallbackPower_true_step07868]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 80/123; source exponent prefix 2417851634725658725187583. -/
theorem fallbackPower_true_step08068 : qpow4 (limbs68 4 1 2 0) 2417851634725658725187583 = limbs68 1068401221 148516269 1794468440 423974341 := by
  change qpow4 (limbs68 4 1 2 0) (2*1208925817362829362593791+1) = limbs68 1068401221 148516269 1794468440 423974341
  rw [qpow4_odd68,fallbackPower_true_step07968]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

/-- Binary cell 81/123; source exponent prefix 4835703269451317450375167. -/
theorem fallbackPower_true_step08168 : qpow4 (limbs68 4 1 2 0) 4835703269451317450375167 = limbs68 1233489729 643647968 1304227356 541646123 := by
  change qpow4 (limbs68 4 1 2 0) (2*2417851634725658725187583+1) = limbs68 1233489729 643647968 1304227356 541646123
  rw [qpow4_odd68,fallbackPower_true_step08068]
  funext i
  fin_cases i <;> norm_num [qm4,limbs68,ca4,cm4,fs4,fa4,fn4,fm4,f4]

#print axioms fallbackPower_true_step07468
#print axioms fallbackPower_true_step07568
#print axioms fallbackPower_true_step07668
#print axioms fallbackPower_true_step07768
#print axioms fallbackPower_true_step07868
#print axioms fallbackPower_true_step07968
#print axioms fallbackPower_true_step08068
#print axioms fallbackPower_true_step08168
end PTOP.AspisPrivacyCertificate62
