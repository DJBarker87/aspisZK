import AspisSemanticPoseidonGroupLoop
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

def stateColumnNat (state : Array aspis_core.field.QM31 16#usize)
    (c : Fin 4) (j : Fin (4#usize).val) : Nat :=
  stateNat state c.val j + stateNat state (4+c.val) j +
    stateNat state (8+c.val) j + stateNat state (12+c.val) j

/-- All column-sum addresses are exact on either supported platform width. -/
theorem state_column_offsets (c : Usize) (hc : c.val < 4) :
    (Usize.wrapping_add 4#usize c).val = 4+c.val ∧
    (Usize.wrapping_add 8#usize c).val = 8+c.val ∧
    (Usize.wrapping_add 12#usize c).val = 12+c.val := by
  have hw : 16 < UScalar.size UScalarTy.Usize := by
    rw [UScalar.size_def]
    change 16 < 2^System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  simp only [Usize.wrapping_add_val_eq,
    show (4#usize).val=4 from by scalar_tac,
    show (8#usize).val=8 from by scalar_tac,
    show (12#usize).val=12 from by scalar_tac]
  exact ⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)⟩

/-- The raw column-sum cell, including all three no-wrap additions. -/
theorem state_external_column_cell (state : Array aspis_core.field.QM31 16#usize)
    (c limb : Usize) (hc : c.val < 4) (hl : limb.val < 4) :
    ∃ raw, external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
        (state,c) limb = .ok (raw,(state,c)) ∧
      raw.val = stateColumnNat state ⟨c.val,hc⟩ ⟨limb.val,by scalar_tac⟩ ∧
      raw.val < 2^34 := by
  obtain ⟨h4,h8,h12⟩ := state_column_offsets c hc
  let j : Fin (4#usize).val := ⟨limb.val,by scalar_tac⟩
  let x0 := arrayAt (stateLimbs (arrayAt state ⟨c.val,by scalar_tac⟩)) j
  let x1 := arrayAt (stateLimbs (arrayAt state ⟨4+c.val,by scalar_tac⟩)) j
  let x2 := arrayAt (stateLimbs (arrayAt state ⟨8+c.val,by scalar_tac⟩)) j
  let x3 := arrayAt (stateLimbs (arrayAt state ⟨12+c.val,by scalar_tac⟩)) j
  have hx0 := U32.le_max x0
  have hx1 := U32.le_max x1
  have hx2 := U32.le_max x2
  have hx3 := U32.le_max x3
  change x0.val ≤ 4294967295 at hx0
  change x1.val ≤ 4294967295 at hx1
  change x2.val ≤ 4294967295 at hx2
  change x3.val ≤ 4294967295 at hx3
  have ix0 := array_index_at state c (by scalar_tac)
  have ix1 := array_index_at state (Usize.wrapping_add 4#usize c) (by rw [h4]; scalar_tac)
  have ix2 := array_index_at state (Usize.wrapping_add 8#usize c) (by rw [h8]; scalar_tac)
  have ix3 := array_index_at state (Usize.wrapping_add 12#usize c) (by rw [h12]; scalar_tac)
  simp only [external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut,
    uncurry,ix0,ix1,ix2,ix3,bind_ok,lift,h4,h8,h12,
    show ∀ q, extension_limbs q = .ok (stateLimbs q) from fun _ => rfl]
  change ∃ raw : U64, (do
    let a ← Array.index_usize (stateLimbs (arrayAt state ⟨c.val,by scalar_tac⟩)) limb
    let b ← Array.index_usize (stateLimbs (arrayAt state ⟨4+c.val,by scalar_tac⟩)) limb
    let d ← Array.index_usize (stateLimbs (arrayAt state ⟨8+c.val,by scalar_tac⟩)) limb
    let e ← Array.index_usize (stateLimbs (arrayAt state ⟨12+c.val,by scalar_tac⟩)) limb
    Result.ok (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
      (core.convert.num.FromU64U32.from a) (core.convert.num.FromU64U32.from b))
      (core.convert.num.FromU64U32.from d)) (core.convert.num.FromU64U32.from e),(state,c))) =
      .ok (raw,(state,c)) ∧ _
  have ix (q : aspis_core.field.QM31) := array_index_at (stateLimbs q) limb (by scalar_tac)
  simp only [ix,bind_tc_eq,bind_ok]
  refine ⟨_,rfl,?_,?_⟩
  · have en : stateColumnNat state ⟨c.val,hc⟩ j = x0.val+x1.val+x2.val+x3.val := by
      simp [stateColumnNat,stateNat,x0,x1,x2,x3,show c.val<16 from by omega,
        show 4+c.val<16 from by omega,show 8+c.val<16 from by omega,show 12+c.val<16 from by omega]
    rw [en]
    simp only [U64.wrapping_add_val_eq,UScalar.size_def,
      core.convert.num.FromU64U32.from_val_eq,show UScalarTy.U64.numBits=64 from rfl,Nat.reducePow]
    change (((x0.val+x1.val)%18446744073709551616+x2.val)%18446744073709551616+x3.val)%18446744073709551616 = _
    omega
  · simp only [U64.wrapping_add_val_eq,UScalar.size_def,
      core.convert.num.FromU64U32.from_val_eq,show UScalarTy.U64.numBits=64 from rfl,Nat.reducePow]
    change (((x0.val+x1.val)%18446744073709551616+x2.val)%18446744073709551616+x3.val)%18446744073709551616 < _
    omega

#print axioms state_column_offsets
#print axioms state_external_column_cell
end AspisRefine.Semantic
