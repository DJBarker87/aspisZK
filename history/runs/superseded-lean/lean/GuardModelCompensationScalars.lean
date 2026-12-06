import GuardModelDetBridge

/-! G2 scalar coordinate core before gamma powers or canonical sources are
inserted. Three symbolic wide values are the smallest Cramer carrier. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.GuardSufficiencyCompensation

 theorem wide_cramerA_coordinates (g d z : WideE) :
    coefficientA (widePair g) (widePair d) (widePair z)=
      (z.re*d.im-z.im*d.re)/(g.re*d.im-g.im*d.re) := by
  simp only [coefficientA,determinant,widePair_re,widePair_im]

 theorem wide_cramerB_coordinates (g d z : WideE) :
    coefficientB (widePair g) (widePair d) (widePair z)=
      (g.re*z.im-g.im*z.re)/(g.re*d.im-g.im*d.re) := by
  simp only [coefficientB,determinant,widePair_re,widePair_im]

 theorem wide_cramer_pair_coordinates (g d z : WideE) :
    (coefficientA (widePair g) (widePair d) (widePair z),
     coefficientB (widePair g) (widePair d) (widePair z)) =
      ((z.re*d.im-z.im*d.re)/(g.re*d.im-g.im*d.re),
       (g.re*z.im-g.im*z.re)/(g.re*d.im-g.im*d.re)) :=
  Prod.ext (wide_cramerA_coordinates g d z) (wide_cramerB_coordinates g d z)

 def model_compensation_pair_coordinates {Ch : Type} (c : Public Ch) (lane : Fin 10) :=
  wide_cramer_pair_coordinates (c.gamma^27) (c.gamma^28) (c.gamma^(16+lane.val))

#print model_compensation_pair_coordinates
#print axioms wide_cramerA_coordinates
#print axioms wide_cramerB_coordinates
#print axioms wide_cramer_pair_coordinates
#print axioms model_compensation_pair_coordinates
end PTOP.GuardModel
