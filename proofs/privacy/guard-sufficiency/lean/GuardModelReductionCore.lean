import GuardModelChartInverse

/-! Interpolation residuals are explicit source vectors. Their prefix vanishes
by the checked chart inverse; no kernel or rank premise is introduced. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardModel
open PTOP.EndLink
variable {f E V W : Type*} [Field f] [Field E]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W] {n : Nat}

theorem embedded_scheduled_reconstruct (σ : f →+* E) (cols : Fin n → Fin n → f)
    (passed : scheduledChart cols) (y : Fin n → f) :
    let A : Matrix (Fin n) (Fin n) f := fun i j => cols j i
    ∑ j, σ ((A⁻¹.mulVec y) j) • (fun i => σ (cols j i)) = fun i => σ (y i) := by
  have h := scheduled_sum_reconstruct cols passed y
  funext i
  have hi := congrArg σ (congrFun h i)
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul] using hi

theorem reduced_source_prefix_zero (σ : f →+* E)
    (P : V →ₗ[E] W) (J : (Fin n → E) →ₗ[E] W)
    (cols : Fin n → Fin n → f) (directions : Fin n → V)
    (passed : scheduledChart cols) (x : V) (y : Fin n → f)
    (DirectionEntries : ∀ j, P (directions j) = J (fun i => σ (cols j i)))
    (SourceEntries : P x = J (fun i => σ (y i))) :
    let A : Matrix (Fin n) (Fin n) f := fun i j => cols j i
    P (x - ∑ j, σ ((A⁻¹.mulVec y) j) • directions j) = 0 := by
  let A : Matrix (Fin n) (Fin n) f := fun i j => cols j i
  change P (x - ∑ j, σ ((A⁻¹.mulVec y) j) • directions j) = 0
  rw [map_sub,map_sum]
  simp only [map_smul,DirectionEntries,SourceEntries]
  simp only [←map_smul]
  rw [←map_sum]
  rw [embedded_scheduled_reconstruct σ cols passed y,sub_self]

#print axioms embedded_scheduled_reconstruct
#print axioms reduced_source_prefix_zero
end PTOP.GuardModel
