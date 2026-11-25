import I3PoseidonSumCell
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem poseidon_sum_row_readback (platform : I1.PlatformWord64)
    (state state' : Array aspis_core.field.QM31 16#usize) (offset : Usize) (raw : Array U64 4#usize)
    (ho : offset.val<4)
    (success : aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut
      state offset=ok (raw,state')) :
    state'=state ∧ ∀ l : Fin 4, raw[l.val]!.val=poseidonGroupSum state offset.val l.val := by
  unfold aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut at success
  obtain ⟨raw0,hr,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  refine ⟨rfl,?_⟩
  have result := array_from_copy_readback platform 4#usize (by decide) core.marker.CopyU64
    aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
    (state,offset) 0#u64 raw (fun l value => value.val=poseidonGroupSum state offset.val l) (by
      intro l hl value f' hcall
      obtain ⟨v,hv,ev⟩ := poseidon_group_sum_cell platform state offset l ho hl
      have he := Result.ok_injective (hv.symm.trans hcall)
      cases he
      exact ⟨rfl,ev⟩) hr
  exact fun l => result l.val l.isLt

theorem poseidon_sum_table_readback (platform : I1.PlatformWord64)
    (state : Array aspis_core.field.QM31 16#usize) (sums : Array (Array U64 4#usize) 4#usize)
    (success : aspis_statement.array_from_fn_copy 4#usize (Array.Insts.CoreMarkerCopy 4#usize core.marker.CopyU64)
      aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644
      (Array.repeat 4#usize 0#u64) state=ok sums) :
    ∀ offset l : Fin 4, (sums[offset.val]!)[l.val]!.val=poseidonGroupSum state offset.val l.val := by
  have result := array_from_copy_readback platform 4#usize (by decide)
    (Array.Insts.CoreMarkerCopy 4#usize core.marker.CopyU64)
    aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644
    state (Array.repeat 4#usize 0#u64) sums
    (fun offset row => ∀ l : Fin 4, row[l.val]!.val=poseidonGroupSum state offset l.val) (by
      intro offset ho row state' hcall
      exact poseidon_sum_row_readback platform state state' offset row ho hcall) success
  exact fun offset => result offset.val offset.isLt

#print axioms poseidon_sum_row_readback
#print axioms poseidon_sum_table_readback
end I3
