import EarlyRows

noncomputable section
namespace PTOP.Satisfier.CubeEquation
open PTOP.EarlyRows PTOP.ProtocolRecords
set_option autoImplicit false
variable {K Ch : Type} [Field K] {n : Nat}

/-- Separate the terminal contribution before substituting any payment data. -/
theorem oracle_cube (w : Fin 29 → List K → K)
    (dc : Column K n →ₗ[K] Vec K 56) (shift : Fin 2 → List K → List K)
    (term : (Fin 3 → Fin 17 → K) → List K → Ch → K)
    (ch : Ch) (eta : K) (C : Columns K n) :
    cube n (oracle w dc shift term ch eta C) = row14 w dc C +
      eta * cube n (fun x => term ((traceClaims (row25 dc shift x C)).1) x ch) := by
  have he : oracle w dc shift term ch eta C = fun x =>
      (mask w C x + extraL dc (x.getD (n-2) 0) (x.getD (n-1) 0) (C 28)) +
        eta * term ((traceClaims (row25 dc shift x C)).1) x ch := by
    funext x
    unfold oracle
    ring
  rw [he,cube_add,cube_mul]
  rfl

theorem row14_iff (w : Fin 29 → List K → K)
    (dc : Column K n →ₗ[K] Vec K 56) (shift : Fin 2 → List K → List K)
    (term : (Fin 3 → Fin 17 → K) → List K → Ch → K)
    (ch : Ch) (C : Columns K n) :
    row14 w dc C = cube n (oracle w dc shift term ch 1 C) ↔
      cube n (fun x => term ((traceClaims (row25 dc shift x C)).1) x ch) = 0 := by
  rw [oracle_cube,one_mul]
  constructor
  · intro h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  · intro h
    rw [h,add_zero]

#print axioms oracle_cube
#print axioms row14_iff
end PTOP.Satisfier.CubeEquation
end
