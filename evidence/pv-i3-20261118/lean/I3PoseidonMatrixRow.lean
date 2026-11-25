import I3PoseidonMatrixCell
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem externalMatrixRow_natCast (output a b c d : Nat) :
    (externalMatrixRowNat output a b c d : M31Exact)=
      externalMatrixRow output (a : M31Exact) (b : M31Exact) (c : M31Exact) (d : M31Exact) := by
  unfold externalMatrixRowNat externalMatrixRow
  split <;> simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]

theorem external_matrix_row_readback (platform : I1.PlatformWord64)
    (input : Array (Array U32 4#usize) 4#usize) (output : Usize) (out : aspis_core.field.QM31)
    (ho : output.val<4)
    (success : aspis_statement.state_only_poseidon.external_linear_lazy_row input output=ok out) :
    CanonQM31 out ∧ ∀ l : Fin 4, limbProjection l (absQM31 out)=
      externalMatrixRow output.val (absM31 ((input[0]!)[l.val]!)) (absM31 ((input[1]!)[l.val]!))
        (absM31 ((input[2]!)[l.val]!)) (absM31 ((input[3]!)[l.val]!)) := by
  unfold aspis_statement.state_only_poseidon.external_linear_lazy_row at success
  obtain ⟨raw,hraw,success⟩ := I1.bind_returns _ _ _ success
  have eraw := array_from_copy_readback platform 4#usize (by decide) core.marker.CopyU64
    aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
    (input,output) 0#u64 raw
    (fun i v => v.val=externalMatrixRowNat output.val ((input[0]!)[i]!).val ((input[1]!)[i]!).val
      ((input[2]!)[i]!).val ((input[3]!)[i]!).val) (by
      intro i hi v f' hcall
      obtain ⟨value,hvalue,evalue⟩ := external_matrix_cell_refines input output i ho hi
      have he := Result.ok_injective (hvalue.symm.trans hcall)
      cases he
      exact ⟨rfl,evalue⟩) hraw
  have hb : ∀ l : Fin 4, raw[l.val]!.val<2^62 := by
    intro l
    rw [eraw l.val l.isLt]
    have h := externalMatrixRowNat_bound output.val ((input[0]!)[l.val]!).val ((input[1]!)[l.val]!).val
      ((input[2]!)[l.val]!).val ((input[3]!)[l.val]!).val
      ((input[0]!)[l.val]!).bv.isLt ((input[1]!)[l.val]!).bv.isLt
      ((input[2]!)[l.val]!).bv.isLt ((input[3]!)[l.val]!).bv.isLt
    omega
  obtain ⟨co,eo⟩ := extension_from_raw_limbs_readback raw out hb success
  refine ⟨co,?_⟩
  intro l
  rw [eo l,eraw l.val l.isLt,externalMatrixRow_natCast]
  rfl

#print axioms externalMatrixRow_natCast
#print axioms external_matrix_row_readback
end I3
