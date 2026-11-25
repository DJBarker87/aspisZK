import I3PoseidonSumWords
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem poseidon_group_sum_cell (platform : I1.PlatformWord64)
    (state : Array aspis_core.field.QM31 16#usize) (offset limb : Usize)
    (ho : offset.val<4) (hl : limb.val<4) :
    ∃ value, aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
      (state,offset) limb=ok (value,(state,offset)) ∧ value.val=poseidonGroupSum state offset.val limb.val := by
  have hadd : ∀ d : Usize, d.val≤12 → (Usize.wrapping_add d offset).val=d.val+offset.val := by
    intro d hd
    exact I2.wrap_add_small platform d offset (by omega)
  have r0 := I2.array_index_known12 state offset state[offset.val]!
    (by simpa only [Array.length,Array.property,show (16#usize).val=16 from rfl] using (show offset.val<16 by omega)) rfl
  have read (d : Usize) (hd : d.val≤12) : Array.index_usize state (Usize.wrapping_add d offset)=ok state[d.val+offset.val]! := by
    have h := I2.array_index_known12 state (Usize.wrapping_add d offset) state[(Usize.wrapping_add d offset).val]!
      (by simp only [Array.length,Array.property,show (16#usize).val=16 from rfl,hadd d hd]; omega) rfl
    simpa only [hadd d hd] using h
  have r1 := read 4#usize (by decide)
  have r2 := read 8#usize (by decide)
  have r3 := read 12#usize (by decide)
  simp only [show (4#usize).val=4 from rfl,show (8#usize).val=8 from rfl,show (12#usize).val=12 from rfl] at r1 r2 r3
  have e0 := extension_limbs_index state[offset.val]! limb hl
  have e1 := extension_limbs_index state[4+offset.val]! limb hl
  have e2 := extension_limbs_index state[8+offset.val]! limb hl
  have e3 := extension_limbs_index state[12+offset.val]! limb hl
  unfold aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
  simp only [uncurry_apply_pair,r0,r1,r2,r3,extension_limbs_model_call,e0,e1,e2,e3,lift,bind_ok]
  refine ⟨_,rfl,?_⟩
  simp only [U64.wrapping_add_val_eq,wide_word,UScalar.size_def,UScalarTy.numBits]
  have hb := poseidonGroupSum_bound state offset.val limb.val
  unfold poseidonGroupSum at hb ⊢
  omega

#print axioms poseidon_group_sum_cell
end I3
