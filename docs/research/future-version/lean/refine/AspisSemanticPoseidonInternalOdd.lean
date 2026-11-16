import AspisSemanticPoseidonInternalVectors
import AspisSemanticPoseidonInternalSum
import AspisM31DotSevenRefine
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
attribute [local irreducible] R0P.poseidonInternalConstants

/-- Actual odd seven-term interpolation; the source index view is shared explicitly. -/
theorem state_internal_odd_refines (low : Array aspis_core.field.QM31 16#usize)
    (hl : ∀ j, CanonQM31 (arrayAt low j)) :
    ∃ out, aspis_core.field.qm31_m31_dot (stateInternalWeights low).to_slice stateInternalOdd.to_slice = .ok out ∧
      CanonQM31 out ∧ absQM31 out =
      (List.ofFn (fun i : Fin 7 => (fun j : Fin 16 => absQM31 (arrayAt low j)) ⟨i.val+2,by omega⟩ *
        R0P.poseidonInternalConstants ⟨2*i.val+1,by omega⟩)).foldl (·+·) 0 := by
  obtain ⟨out,ho,co,eo⟩ := qm31_m31_dot7_refines (arrayAt low ⟨2,by scalar_tac⟩) (arrayAt low ⟨3,by scalar_tac⟩) (arrayAt low ⟨4,by scalar_tac⟩) (arrayAt low ⟨5,by scalar_tac⟩) (arrayAt low ⟨6,by scalar_tac⟩) (arrayAt low ⟨7,by scalar_tac⟩) (arrayAt low ⟨8,by scalar_tac⟩)
    (arrayAt aspis_statement.poseidon2.INTERNAL ⟨1,by scalar_tac⟩) (arrayAt aspis_statement.poseidon2.INTERNAL ⟨3,by scalar_tac⟩) (arrayAt aspis_statement.poseidon2.INTERNAL ⟨5,by scalar_tac⟩) (arrayAt aspis_statement.poseidon2.INTERNAL ⟨7,by scalar_tac⟩) (arrayAt aspis_statement.poseidon2.INTERNAL ⟨9,by scalar_tac⟩) (arrayAt aspis_statement.poseidon2.INTERNAL ⟨11,by scalar_tac⟩) (arrayAt aspis_statement.poseidon2.INTERNAL ⟨13,by scalar_tac⟩) (state_internal_weights_canon low hl) state_internal_odd_canon
  refine ⟨out,ho,co,?_⟩
  calc
    absQM31 out = absQM31 (arrayAt low ⟨2,by scalar_tac⟩) * R0P.poseidonInternalConstants 1 +
      absQM31 (arrayAt low ⟨3,by scalar_tac⟩) * R0P.poseidonInternalConstants 3 +
      absQM31 (arrayAt low ⟨4,by scalar_tac⟩) * R0P.poseidonInternalConstants 5 +
      absQM31 (arrayAt low ⟨5,by scalar_tac⟩) * R0P.poseidonInternalConstants 7 +
      absQM31 (arrayAt low ⟨6,by scalar_tac⟩) * R0P.poseidonInternalConstants 9 +
      absQM31 (arrayAt low ⟨7,by scalar_tac⟩) * R0P.poseidonInternalConstants 11 +
      absQM31 (arrayAt low ⟨8,by scalar_tac⟩) * R0P.poseidonInternalConstants 13 := by
      rw [eo]
      simp only [absM31,map_natCast]
      exact (congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg (fun x : QM31Exact => absQM31 (arrayAt low ⟨2,by scalar_tac⟩)*x) (state_internal_constant_model 1)) (congrArg (fun x : QM31Exact => absQM31 (arrayAt low ⟨3,by scalar_tac⟩)*x) (state_internal_constant_model 3))) (congrArg (fun x : QM31Exact => absQM31 (arrayAt low ⟨4,by scalar_tac⟩)*x) (state_internal_constant_model 5))) (congrArg (fun x : QM31Exact => absQM31 (arrayAt low ⟨5,by scalar_tac⟩)*x) (state_internal_constant_model 7))) (congrArg (fun x : QM31Exact => absQM31 (arrayAt low ⟨6,by scalar_tac⟩)*x) (state_internal_constant_model 9))) (congrArg (fun x : QM31Exact => absQM31 (arrayAt low ⟨7,by scalar_tac⟩)*x) (state_internal_constant_model 11))) (congrArg (fun x : QM31Exact => absQM31 (arrayAt low ⟨8,by scalar_tac⟩)*x) (state_internal_constant_model 13)))
    _ = _ := state_internal_odd_sum_model (fun j => absQM31 (arrayAt low j))

#print axioms state_internal_odd_refines
end AspisRefine.Semantic
