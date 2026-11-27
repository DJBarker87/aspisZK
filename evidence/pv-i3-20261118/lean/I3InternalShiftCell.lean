import I3InternalShiftWords
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

theorem wide_byte_i3 (w : U8) : (core.convert.num.FromU32U8.from w).val=w.val := by
  change (UScalar.cast .U32 w).val=w.val
  rw [UScalar.cast_val_eq]
  have hw := w.bv.isLt
  change w.val<2^8 at hw
  apply Nat.mod_eq_of_lt
  change w.val<2^32
  omega

theorem internal_shift_cell (platform : I1.PlatformWord64)
    (full : Array U64 4#usize) (limbs : Array U32 4#usize) (lane k : Usize)
    (hl : 1≤lane.val ∧ lane.val<16) (hk : k.val<4) (hf : full[k.val]!.val<2^41) :
    ∃ v, aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
      (full,limbs,lane) k=ok (v,(full,limbs,lane)) ∧ v.val=full[k.val]!.val+
        limbs[k.val]!.val*2^aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS[lane.val-1]!.val := by
  let idx := Usize.wrapping_sub lane 1#usize
  have ei : idx.val=lane.val-1 := by
    simpa only [idx,show (1#usize).val=1 from rfl] using I2.wrap_sub_small platform lane 1#usize (by simp; omega)
  have hr : Array.index_usize aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS idx=
      ok aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS[lane.val-1]! := by
    have h := I2.array_index_known12 aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS idx
      aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS[idx.val]! (by simp [Array.length,Array.property,ei]; omega) rfl
    simpa only [ei] using h
  unfold aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
  simp only [uncurry_apply_pair,array4_index_i3 full k hk,array4_index_i3 limbs k hk,lift,bind_ok]
  change ∃ v, (do
    let shift ← Array.index_usize aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS idx
    ok (U64.wrapping_add full[k.val]! (U64.wrapping_shl (core.convert.num.FromU64U32.from limbs[k.val]!)
      (core.convert.num.FromU32U8.from shift)),(full,limbs,lane)))=ok (v,(full,limbs,lane)) ∧ _
  rw [hr]
  simp only [bind_ok]
  refine ⟨_,rfl,?_⟩
  have hs := internal_shift_bound lane.val hl
  have hw := limbs[k.val]!.bv.isLt
  change limbs[k.val]!.val<2^32 at hw
  have es : (U64.wrapping_shl (core.convert.num.FromU64U32.from limbs[k.val]!)
      (core.convert.num.FromU32U8.from aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS[lane.val-1]!)).val=
      limbs[k.val]!.val*2^aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS[lane.val-1]!.val := by
    rw [u64_shift_small _ _ (by rw [wide_word]; exact hw) (by rw [wide_byte_i3]; exact hs),wide_word,wide_byte_i3]
  have hp : 2^aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS[lane.val-1]!.val≤65536 := by
    exact Nat.pow_le_pow_right (by decide) hs
  rw [u64_wrap_add_small _ _ (by rw [es]; nlinarith),es]

#print axioms internal_shift_cell
end I3
