import GuardModelSectionCore

/-! Pure diagonal-sum and inverse-chart transport before the model source.
The one-coordinate F3 test does not evaluate a concrete large matrix. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardModel
variable {f V W X : Type*} [Field f] [AddCommGroup V] [Module f V]
  [AddCommGroup W] [Module f W] [AddCommGroup X] [Module f X]

 theorem diagonal_lift_sum {m : Nat} (lifts : Fin m → V →ₗ[f] W)
    (x : Fin m → V) (lane : Fin m) (v : V)
    (entries : ∀ other, x other=if other=lane then v else 0) :
    ∑ other, lifts other (x other)=lifts lane v := by
  classical
  simp only [entries]
  rw [Finset.sum_eq_single lane]
  · simp
  · intro other _ hne
    simp [hne]
  · simp

 theorem mapped_inverse_source_lift {n : Nat} (F : W →ₗ[f] X)
    (cols : Fin n → Fin n → f) (directions : Fin n → W) (x : Fin n → f) :
    F (inverseSourceLift cols directions x)=
      ∑ j, ((chartMatrix cols)⁻¹.mulVec x) j • F (directions j) := by
  rw [inverseSourceLift_apply,map_sum]
  simp only [map_smul]

 theorem smallest_diagonal_lift :
    (∑ other : Fin 1, (LinearMap.id : (Fin 1 → ZMod 3) →ₗ[ZMod 3] (Fin 1 → ZMod 3))
      (if other=0 then (fun _ => 1) else 0))=fun _ => 1 := by
  exact diagonal_lift_sum (fun _ => LinearMap.id) _ 0 (fun _ => 1) (fun _ => rfl)

#print axioms diagonal_lift_sum
#print axioms mapped_inverse_source_lift
#print axioms smallest_diagonal_lift
end PTOP.GuardModel
