import GuardModelChartCore

/-! Construct a linear source lift from an actual searched square chart.
No right-section premise is assumed. Concrete entry identities must still
be supplied by the model source theorems, not by desired range assertions. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardModel
open PTOP.EndLink PTOP.GuardSufficiencySearch
variable {f V W : Type*} [Field f] [AddCommGroup V] [Module f V]
  [AddCommGroup W] [Module f W] {n : Nat}

def chartMatrix (cols : Fin n → Fin n → f) : Matrix (Fin n) (Fin n) f :=
  fun i j => cols j i

def inverseSourceLift (cols : Fin n → Fin n → f) (directions : Fin n → V) :
    (Fin n → f) →ₗ[f] V :=
  ∑ j, ((LinearMap.proj j).comp
    (chartMatrix cols)⁻¹.mulVecLin).smulRight (directions j)

theorem inverseSourceLift_apply (cols : Fin n → Fin n → f)
    (directions : Fin n → V) (x : Fin n → f) :
    inverseSourceLift cols directions x =
      ∑ j, ((chartMatrix cols)⁻¹.mulVec x) j • directions j := by
  simp [inverseSourceLift]

theorem searched_source_section (own : V →ₗ[f] (Fin n → f))
    (directions : Fin n → V) (cols : Fin n → Fin n → f)
    (Entries : ∀ j, own (directions j) = cols j)
    (passed : (searchColumns (List.ofFn cols)).rank = n) :
    own.comp (inverseSourceLift cols directions) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply,inverseSourceLift_apply,map_sum]
  simp only [map_smul,Entries,LinearMap.id_apply]
  exact searched_sum_reconstruct cols passed x

theorem inverse_source_aggregate_zero (aggregate : V →ₗ[f] W)
    (directions : Fin n → V) (cols : Fin n → Fin n → f)
    (Zero : ∀ j, aggregate (directions j) = 0) :
    aggregate.comp (inverseSourceLift cols directions) = 0 := by
  apply LinearMap.ext
  intro x
  simp [LinearMap.comp_apply,inverseSourceLift_apply,map_sum,map_smul,Zero]

theorem smallest_source_section :
    (LinearMap.id : (Fin 1 → ZMod 3) →ₗ[ZMod 3] (Fin 1 → ZMod 3)).comp
      (inverseSourceLift (fun _ _ => 1) (fun _ _ => 1)) = LinearMap.id := by
  apply searched_source_section _ _ (fun _ _ => 1) (fun _ => rfl)
  rw [searchColumns_rank_ofFn]
  have he : (Matrix.of fun (_ _ : Fin 1) => (1 : ZMod 3)) = 1 := by
    ext i j
    simp [Matrix.one_apply,Subsingleton.elim i j]
  rw [he]
  simp

#print axioms searched_source_section
#print axioms inverse_source_aggregate_zero
#print axioms smallest_source_section
end PTOP.GuardModel
