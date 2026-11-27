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

/-- Actual even seven-term interpolation; the source index view is shared explicitly. -/
theorem state_internal_even_refines (low : Array aspis_core.field.QM31 16#usize)
    (hl : ∀ j, CanonQM31 (arrayAt low j)) :
    ∃ out, aspis_core.field.qm31_m31_dot (stateInternalWeights low).to_slice stateInternalEven.to_slice = .ok out ∧
      CanonQM31 out ∧ absQM31 out =
      (List.ofFn (fun i : Fin 7 => (fun j : Fin 16 => absQM31 (arrayAt low j)) ⟨i.val+2,by omega⟩ *
        R0P.poseidonInternalConstants ⟨2*i.val+0,by omega⟩)).foldl (·+·) 0 := by
  obtain ⟨out,ho,co,eo⟩ := qm31_m31_dot7_refines (arrayAt low ⟨2,by scalar_tac⟩) (arrayAt low ⟨3,by scalar_tac⟩) (arrayAt low ⟨4,by scalar_tac⟩) (arrayAt low ⟨5,by scalar_tac⟩) (arrayAt low ⟨6,by scalar_tac⟩) (arrayAt low ⟨7,by scalar_tac⟩) (arrayAt low ⟨8,by scalar_tac⟩)
    (arrayAt aspis_statement.poseidon2.INTERNAL ⟨0,by scalar_tac⟩) (arrayAt aspis_statement.poseidon2.INTERNAL ⟨2,by scalar_tac⟩) (arrayAt aspis_statement.poseidon2.INTERNAL ⟨4,by scalar_tac⟩) (arrayAt aspis_statement.poseidon2.INTERNAL ⟨6,by scalar_tac⟩) (arrayAt aspis_statement.poseidon2.INTERNAL ⟨8,by scalar_tac⟩) (arrayAt aspis_statement.poseidon2.INTERNAL ⟨10,by scalar_tac⟩) (arrayAt aspis_statement.poseidon2.INTERNAL ⟨12,by scalar_tac⟩) (state_internal_weights_canon low hl) state_internal_even_canon
  refine ⟨out,ho,co,?_⟩
  calc
    absQM31 out = absQM31 (arrayAt low ⟨2,by scalar_tac⟩) * R0P.poseidonInternalConstants 0 +
      absQM31 (arrayAt low ⟨3,by scalar_tac⟩) * R0P.poseidonInternalConstants 2 +
      absQM31 (arrayAt low ⟨4,by scalar_tac⟩) * R0P.poseidonInternalConstants 4 +
      absQM31 (arrayAt low ⟨5,by scalar_tac⟩) * R0P.poseidonInternalConstants 6 +
      absQM31 (arrayAt low ⟨6,by scalar_tac⟩) * R0P.poseidonInternalConstants 8 +
      absQM31 (arrayAt low ⟨7,by scalar_tac⟩) * R0P.poseidonInternalConstants 10 +
      absQM31 (arrayAt low ⟨8,by scalar_tac⟩) * R0P.poseidonInternalConstants 12 := by
      rw [eo]
      simp only [absM31,map_natCast]
      exact (congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg (fun x : QM31Exact => absQM31 (arrayAt low ⟨2,by scalar_tac⟩)*x) (state_internal_constant_model 0)) (congrArg (fun x : QM31Exact => absQM31 (arrayAt low ⟨3,by scalar_tac⟩)*x) (state_internal_constant_model 2))) (congrArg (fun x : QM31Exact => absQM31 (arrayAt low ⟨4,by scalar_tac⟩)*x) (state_internal_constant_model 4))) (congrArg (fun x : QM31Exact => absQM31 (arrayAt low ⟨5,by scalar_tac⟩)*x) (state_internal_constant_model 6))) (congrArg (fun x : QM31Exact => absQM31 (arrayAt low ⟨6,by scalar_tac⟩)*x) (state_internal_constant_model 8))) (congrArg (fun x : QM31Exact => absQM31 (arrayAt low ⟨7,by scalar_tac⟩)*x) (state_internal_constant_model 10))) (congrArg (fun x : QM31Exact => absQM31 (arrayAt low ⟨8,by scalar_tac⟩)*x) (state_internal_constant_model 12)))
    _ = _ := state_internal_even_sum_model (fun j => absQM31 (arrayAt low j))

#print axioms state_internal_even_refines
end AspisRefine.Semantic
