import OracleMaskLinear41c
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def maskIndex41 (i : Nat) : Fin 29 := ⟨i % 29, Nat.mod_lt _ (by decide)⟩

def selectedMaskMap41 (coord : Nat → Polynomial QM31Exact) :
    (Fin 29 → Polynomial QM31Exact) →ₗ[Polynomial QM31Exact] Polynomial QM31Exact where
  toFun v := selectedMaskPolynomial (fun i => v (maskIndex41 i))
    (fun i => v (maskIndex41 (16+i))) (v 27) coord
  map_add' a b := by
    exact selectedMask_add41 (fun i => a (maskIndex41 i)) (fun i => b (maskIndex41 i))
      (fun i => a (maskIndex41 (16+i))) (fun i => b (maskIndex41 (16+i))) (a 27) (b 27) coord
  map_smul' t a := by
    simpa only [RingHom.id_apply, smul_eq_mul, Pi.smul_apply] using
      selectedMask_mul41 t (fun i => a (maskIndex41 i)) (fun i => a (maskIndex41 (16+i))) (a 27) coord

#check selectedMaskMap41
#print axioms selectedMaskMap41
end I3
