import AspisSemanticPoseidonPackedExternal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- The two emitted nonlinear loops are definitionally the same source computation. -/
theorem state_packed_nonlinear_eq (state constants : Array aspis_core.field.QM31 16#usize)
    (iter : core.ops.range.Range Usize) :
    full_round_packed_loop iter state constants = full_round_loop iter state constants := by rfl

/-- Actual packed full-round output is the group packing of the existing full round. -/
theorem state_full_round_packed_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (state constants : Array aspis_core.field.QM31 16#usize)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (hk : ∀ j, CanonQM31 (arrayAt constants j)) :
    ∃ out, full_round_packed state constants = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ g : Fin 4, absQM31 (arrayAt out g) =
        R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
          (fun k : Fin 4 => R0P.poseidonFullRound (fun j => absQM31 (arrayAt state j))
            (fun j => absQM31 (arrayAt constants j))
            ⟨4*g.val+k.val,by have := g.isLt; have := k.isLt; omega⟩)) := by
  obtain ⟨a,ha,ca,ea⟩ := state_full_nonlinear_loop state constants 0#usize 16#usize (by decide) hc hk
  obtain ⟨out,ho,co,eo⟩ := state_external_packed_refines contract a ca
  refine ⟨out,?_,co,?_⟩
  · simp only [full_round_packed,state_packed_nonlinear_eq,aspis_statement.poseidon2.POSEIDON2_WIDTH,ha,bind_ok]
    exact ho
  · intro g
    rw [eo]
    have ee : (fun j : Fin 16 => absQM31 (arrayAt a j)) =
        (fun j : Fin 16 => R0P.poseidonPow5 (absQM31 (arrayAt state j)+absQM31 (arrayAt constants j))) := by
      funext j
      simpa only [show (0#usize).val=0 from by scalar_tac,show (16#usize).val=16 from by scalar_tac,
        Nat.zero_le,j.isLt,and_self,ite_true] using ea j
    rw [ee]; rfl

#print axioms state_packed_nonlinear_eq
#print axioms state_full_round_packed_refines
end AspisRefine.Semantic
