import AspisSemanticPoseidonOutput
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- Total-view limbs reconstruct the abstraction on an in-bounds state lane. -/
theorem state_nat_tower (state : Array aspis_core.field.QM31 16#usize)
    (k : Nat) (hk : k < 16) :
    stateTower (fun j => (stateNat state k j : M31Exact)) =
      absQM31 (arrayAt state ⟨k,by scalar_tac⟩) := by
  simp only [stateNat,dif_pos hk]
  exact stateTower_limbs _

/-- Ordered raw coordinate sums reconstruct the existing tower addition. -/
theorem state_column_nat_tower (state : Array aspis_core.field.QM31 16#usize) (c : Fin 4) :
    stateTower (fun j => (stateColumnNat state c j : M31Exact)) =
      absQM31 (arrayAt state ⟨c.val,by have := c.isLt; scalar_tac⟩) +
      absQM31 (arrayAt state ⟨4+c.val,by have := c.isLt; scalar_tac⟩) +
      absQM31 (arrayAt state ⟨8+c.val,by have := c.isLt; scalar_tac⟩) +
      absQM31 (arrayAt state ⟨12+c.val,by have := c.isLt; scalar_tac⟩) := by
  simp only [stateColumnNat,Nat.cast_add,stateTower_add]
  rw [state_nat_tower _ _ (by have := c.isLt; omega),
    state_nat_tower _ _ (by have := c.isLt; omega),
    state_nat_tower _ _ (by have := c.isLt; omega),
    state_nat_tower _ _ (by have := c.isLt; omega)]

/-- The whole pinned external linear layer against the unchanged model. -/
theorem state_external_linear_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (state : Array aspis_core.field.QM31 16#usize)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) :
    ∃ out, external_linear_lazy state = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 16, absQM31 (arrayAt out j) =
        R0P.poseidonExternalLinear (fun k => absQM31 (arrayAt state k)) j) := by
  obtain ⟨a,ha,ca,ea⟩ := state_external_group_loop contract state 0#usize hc
  have eg (j : Fin (16#usize).val) : absQM31 (arrayAt a j) =
      stateGroupMat state ⟨j.val/4,by have := j.isLt; scalar_tac⟩
        ⟨j.val%4,Nat.mod_lt _ (by decide)⟩ := by
    simpa only [show (0#usize).val=0 from by scalar_tac,Nat.zero_le,ite_true] using ea j
  obtain ⟨sums,hs,es⟩ := state_external_columns a
  have bs (c j) : (arrayAt (arrayAt sums c) j).val < 2^34 := by
    rw [es]; exact state_column_bound a _ j
  obtain ⟨out,ho,co,eo⟩ := state_external_output_loop a sums 0#usize ca bs
  refine ⟨out,?_,co,?_⟩
  · simp only [external_linear_lazy,ha,hs,bind_ok]
    exact ho
  · intro j
    rw [eo]
    simp only [show (0#usize).val=0 from by scalar_tac,Nat.zero_le,ite_true]
    rw [eg]
    let c : Fin 4 := ⟨j.val%4,Nat.mod_lt _ (by decide)⟩
    have ec : stateColumnTower sums j.val =
        stateTower (fun k => (stateColumnNat a c k : M31Exact)) := by
      unfold stateColumnTower
      congr 1
      funext k
      rw [es]
    rw [ec,state_column_nat_tower]
    have e0 := eg ⟨c.val,by have := c.isLt; scalar_tac⟩
    have e1 := eg ⟨4+c.val,by have := c.isLt; scalar_tac⟩
    have e2 := eg ⟨8+c.val,by have := c.isLt; scalar_tac⟩
    have e3 := eg ⟨12+c.val,by have := c.isLt; scalar_tac⟩
    have hcv := c.isLt
    simp only [Nat.div_eq_of_lt hcv,Nat.mod_eq_of_lt hcv] at e0
    simp only [show (4+c.val)/4=1 from by omega,show (4+c.val)%4=c.val from by omega] at e1
    simp only [show (8+c.val)/4=2 from by omega,show (8+c.val)%4=c.val from by omega] at e2
    simp only [show (12+c.val)/4=3 from by omega,show (12+c.val)%4=c.val from by omega] at e3
    rw [e0,e1,e2,e3]
    simp only [stateGroupMat,R0P.poseidonExternalLinear,zero_add]
    rfl

#print axioms state_nat_tower
#print axioms state_column_nat_tower
#print axioms state_external_linear_refines
end AspisRefine.Semantic
