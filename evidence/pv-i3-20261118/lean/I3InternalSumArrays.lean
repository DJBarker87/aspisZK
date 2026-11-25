import I3InternalSumCells
import I3PackedMappedTable
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem internal_full_sum_array (part : Array U64 4#usize) (old : Array U32 4#usize) (out : Array U64 4#usize)
    (hb : ∀ l : Fin 4, part[l.val]!.val<2^40)
    (success : core.array.from_fn 4#usize
      aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
      (part,old)=ok out) : ∀ l : Fin 4, out[l.val]!.val=part[l.val]!.val+old[l.val]!.val := by
  have read := I2.from_fn_indexed 4#usize
    aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
    (fun i v => v.val=part[i]!.val+old[i]!.val) (fun c => c=(part,old)) (part,old) out rfl (by
      intro c i v c' hc hi hcall
      subst c
      have hb' : part[i.val]!.val<2^40 := hb ⟨i.val,hi⟩
      obtain ⟨actual,hactual,eactual⟩ := internal_full_sum_cell part old i hi hb'
      have he := Result.ok_injective (hactual.symm.trans hcall)
      cases he
      exact ⟨eactual,rfl⟩) success
  intro l
  exact read l.val l.isLt

theorem internal_zero_sum_array (part : Array U64 4#usize) (old : Array U32 4#usize) (out : Array U64 4#usize)
    (hb : ∀ l : Fin 4, part[l.val]!.val<2^40) (co : ∀ l : Fin 4, CanonM31 old[l.val]!)
    (success : core.array.from_fn 4#usize
      aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64
      (part,old)=ok out) : ∀ l : Fin 4, out[l.val]!.val=part[l.val]!.val+P-old[l.val]!.val := by
  have read := I2.from_fn_indexed 4#usize
    aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64
    (fun i v => v.val=part[i]!.val+P-old[i]!.val) (fun c => c=(part,old)) (part,old) out rfl (by
      intro c i v c' hc hi hcall
      subst c
      have hb' : part[i.val]!.val<2^40 := hb ⟨i.val,hi⟩
      have co' : CanonM31 old[i.val]! := co ⟨i.val,hi⟩
      obtain ⟨actual,hactual,eactual⟩ := internal_zero_sum_cell part old i hi hb' co'
      have he := Result.ok_injective (hactual.symm.trans hcall)
      cases he
      exact ⟨eactual,rfl⟩) success
  intro l
  exact read l.val l.isLt

#print axioms internal_full_sum_array
#print axioms internal_zero_sum_array
end I3
