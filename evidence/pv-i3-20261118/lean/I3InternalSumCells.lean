import I3InternalSumLoop
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem internal_full_sum_cell (part : Array U64 4#usize) (old : Array U32 4#usize)
    (k : Usize) (hk : k.val<4) (hb : part[k.val]!.val<2^40) :
    ∃ v, aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
      (part,old) k=ok (v,(part,old)) ∧ v.val=part[k.val]!.val+old[k.val]!.val := by
  unfold aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
  simp only [uncurry_apply_pair,array4_index_i3 part k hk,array4_index_i3 old k hk,lift,bind_ok]
  refine ⟨_,rfl,?_⟩
  have ho:=old[k.val]!.bv.isLt
  change old[k.val]!.val<2^32 at ho
  rw [u64_wrap_add_small _ _ (by simpa only [wide_word] using (show part[k.val]!.val+old[k.val]!.val<2^64 by omega))]
  rfl

theorem internal_zero_sum_cell (part : Array U64 4#usize) (old : Array U32 4#usize)
    (k : Usize) (hk : k.val<4) (hb : part[k.val]!.val<2^40) (co : CanonM31 old[k.val]!) :
    ∃ v, aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
      (part,old) k=ok (v,(part,old)) ∧ v.val=part[k.val]!.val+P-old[k.val]!.val := by
  unfold aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
  simp only [uncurry_apply_pair,array4_index_i3 part k hk,array4_index_i3 old k hk,lift,bind_ok]
  refine ⟨_,rfl,?_⟩
  have hc : old[k.val]!.val<P := co
  have eP : (core.convert.num.FromU64U32.from aspis_core.field.P).val=P := by simp [wide_word,aspis_core.field.P,P]
  have hadd : (U64.wrapping_add part[k.val]! (core.convert.num.FromU64U32.from aspis_core.field.P)).val=
      part[k.val]!.val+P := by
    rw [u64_wrap_add_small _ _ (by rw [eP]; unfold P; omega),eP]
  rw [u64_wrap_sub_small _ _ (by rw [wide_word,hadd]; omega),hadd,wide_word]

#print axioms internal_full_sum_cell
#print axioms internal_zero_sum_cell
end I3
