import GuardModelReducedSources

/-! Isolate the matrix expression in the residual source identity before
another concrete map-composition attempt. Printed types remain host-side. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54
set_option maxRecDepth 2048
set_option maxHeartbeats 200000

theorem model_interpolation_matrix_expression {Ch : Type} (c : Public Ch) (family : Fin 2) :
    (fun (i j : Fin 22) => interpolation c family j.val i) = interpolationMatrix c family := rfl

/-- Infer the congruence proposition before comparing inverse applications. -/
def model_interpolation_inverse_expression {Ch : Type} (c : Public Ch) (family : Fin 2) :=
  congrArg (fun A : Matrix (Fin 22) (Fin 22) M31 => A⁻¹)
    (model_interpolation_matrix_expression c family)

#print axioms model_interpolation_matrix_expression
#print axioms model_interpolation_inverse_expression
end PTOP.GuardModel
