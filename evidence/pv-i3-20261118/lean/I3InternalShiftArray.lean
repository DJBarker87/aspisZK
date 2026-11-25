import I3InternalShiftCell
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

theorem internal_shift_array (platform : I1.PlatformWord64)
    (full : Array U64 4#usize) (limbs : Array U32 4#usize) (lane : Usize) (out : Array U64 4#usize)
    (hl : 1≤lane.val ∧ lane.val<16) (hf : ∀ l : Fin 4, full[l.val]!.val<2^41)
    (success : core.array.from_fn 4#usize
      aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64
      (full,limbs,lane)=ok out) : ∀ l : Fin 4, out[l.val]!.val=full[l.val]!.val+
      limbs[l.val]!.val*2^aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS[lane.val-1]!.val := by
  have read := I2.from_fn_indexed 4#usize
    aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64
    (fun i v => v.val=full[i]!.val+limbs[i]!.val*2^aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS[lane.val-1]!.val)
    (fun c => c=(full,limbs,lane)) (full,limbs,lane) out rfl (by
      intro c i v c' hc hi hcall
      subst c
      have hf' : full[i.val]!.val<2^41 := hf ⟨i.val,hi⟩
      obtain ⟨actual,hactual,eactual⟩ := internal_shift_cell platform full limbs lane i hl hi hf'
      have he := Result.ok_injective (hactual.symm.trans hcall)
      cases he
      exact ⟨eactual,rfl⟩) success
  intro l
  exact read l.val l.isLt

#print axioms internal_shift_array
end I3
