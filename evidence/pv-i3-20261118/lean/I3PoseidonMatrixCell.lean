import I3PoseidonMatrixWords
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem array4_index_i3 {T : Type} [Inhabited T] (a : Array T 4#usize) (k : Usize) (hk : k.val<4) :
    Array.index_usize a k=ok a[k.val]! :=
  I2.array_index_known12 a k _ (by simpa only [Array.length,Array.property,show (4#usize).val=4 from rfl] using hk) rfl

theorem external_matrix_cell_refines
    (input : Array (Array U32 4#usize) 4#usize) (output k : Usize)
    (ho : output.val<4) (hk : k.val<4) :
    ∃ value, aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
      (input,output) k=ok (value,(input,output)) ∧ value.val=
      externalMatrixRowNat output.val ((input[0]!)[k.val]!).val ((input[1]!)[k.val]!).val
        ((input[2]!)[k.val]!).val ((input[3]!)[k.val]!).val := by
  have r0 := array4_index_i3 input 0#usize (by decide)
  have r1 := array4_index_i3 input 1#usize (by decide)
  have r2 := array4_index_i3 input 2#usize (by decide)
  have r3 := array4_index_i3 input 3#usize (by decide)
  have a0 := array4_index_i3 (input[0]!) k hk
  have a1 := array4_index_i3 (input[1]!) k hk
  have a2 := array4_index_i3 (input[2]!) k hk
  have a3 := array4_index_i3 (input[3]!) k hk
  have b0 := ((input[0]!)[k.val]!).bv.isLt
  have b1 := ((input[1]!)[k.val]!).bv.isLt
  have b2 := ((input[2]!)[k.val]!).bv.isLt
  have b3 := ((input[3]!)[k.val]!).bv.isLt
  change ((input[0]!)[k.val]!).val<2^32 at b0
  change ((input[1]!)[k.val]!).val<2^32 at b1
  change ((input[2]!)[k.val]!).val<2^32 at b2
  change ((input[3]!)[k.val]!).val<2^32 at b3
  unfold aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
  simp only [uncurry_apply_pair,r0,r1,r2,r3,a0,a1,a2,a3,lift,bind_ok,
    show (0#usize).val=0 from rfl,show (1#usize).val=1 from rfl,
    show (2#usize).val=2 from rfl,show (3#usize).val=3 from rfl]
  have cases4 : output.val=0 ∨ output.val=1 ∨ output.val=2 ∨ output.val=3 := by omega
  rcases cases4 with h | h | h | h
  all_goals simp only [h]
  all_goals refine ⟨_,rfl,?_⟩
  all_goals simp only [U64.wrapping_add_val_eq,U64.wrapping_mul_val_eq,wide_word,UScalar.size_def,
    externalMatrixRowNat,UScalarTy.numBits,show (2#u64).val=2 from rfl,show (3#u64).val=3 from rfl]
  all_goals omega

#print axioms array4_index_i3
#print axioms external_matrix_cell_refines
end I3
