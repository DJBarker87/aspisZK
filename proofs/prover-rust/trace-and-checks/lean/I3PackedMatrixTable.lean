import I3PackedLocalMatrixCell
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem packed_local_matrix_row_readback
    (input : Array (Array U32 4#usize) 4#usize) (output : Usize) (row : Array U64 4#usize)
    (ho : output.val<4)
    (success : core.array.from_fn 4#usize
      aspis_statement.state_only_poseidon.external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
      (input,output)=ok row) :
    ∀ l : Fin 4, row[l.val]!.val=externalMatrixRowNat output.val ((input[0]!)[l.val]!).val
      ((input[1]!)[l.val]!).val ((input[2]!)[l.val]!).val ((input[3]!)[l.val]!).val := by
  have read := I2.from_fn_indexed 4#usize
    aspis_statement.state_only_poseidon.external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
    (fun i v => v.val=externalMatrixRowNat output.val ((input[0]!)[i]!).val ((input[1]!)[i]!).val ((input[2]!)[i]!).val ((input[3]!)[i]!).val)
    (fun c => c=(input,output)) (input,output) row rfl (by
      intro c i v c' hc hi hcall
      subst c
      obtain ⟨value,hvalue,evalue⟩ := packed_local_matrix_cell_refines input output i ho hi
      have he := Result.ok_injective (hvalue.symm.trans hcall)
      cases he
      exact ⟨evalue,rfl⟩) success
  intro l
  exact read l.val l.isLt

theorem packed_local_matrix_table_readback
    (input : Array (Array U32 4#usize) 4#usize) (out : Array (Array U64 4#usize) 4#usize)
    (success : core.array.from_fn 4#usize
      aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644 input=ok out) :
    ∀ r l : Fin 4, (out[r.val]!)[l.val]!.val=externalMatrixRowNat r.val ((input[0]!)[l.val]!).val
      ((input[1]!)[l.val]!).val ((input[2]!)[l.val]!).val ((input[3]!)[l.val]!).val := by
  have read := I2.from_fn_indexed 4#usize
    aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644
    (fun i row => ∀ l : Fin 4, row[l.val]!.val=externalMatrixRowNat i ((input[0]!)[l.val]!).val
      ((input[1]!)[l.val]!).val ((input[2]!)[l.val]!).val ((input[3]!)[l.val]!).val)
    (fun c => c=input) input out rfl (by
      intro c i row c' hc hi hcall
      subst c
      change aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut input i=ok (row,c') at hcall
      unfold aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut at hcall
      obtain ⟨actual,hactual,hcall⟩ := I1.bind_returns _ _ _ hcall
      cases Result.ok_injective hcall
      exact ⟨packed_local_matrix_row_readback input i row hi hactual,rfl⟩) success
  intro r l
  exact read r.val r.isLt l

#print axioms packed_local_matrix_row_readback
#print axioms packed_local_matrix_table_readback
end I3
