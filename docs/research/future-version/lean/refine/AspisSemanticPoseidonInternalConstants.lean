import AspisSemanticPoseidonConstants
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- Every source constant-table offset is exact on either supported Usize width. -/
theorem state_internal_constant_offsets (r : Usize) (hr0 : 2≤r.val) (hr1 : r.val<9) :
    (Usize.wrapping_sub r 2#usize).val=r.val-2 ∧
    (Usize.wrapping_mul 2#usize (Usize.wrapping_sub r 2#usize)).val=2*(r.val-2) ∧
    (Usize.wrapping_add (Usize.wrapping_mul 2#usize (Usize.wrapping_sub r 2#usize)) 1#usize).val=2*(r.val-2)+1 := by
  have hw : 16 < UScalar.size UScalarTy.Usize := by
    rw [UScalar.size_def]
    change 16 < 2^System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have sub : (Usize.wrapping_sub r 2#usize).val=r.val-2 := by
    rw [Usize.wrapping_sub_val_eq]
    simp only [show (2#usize).val=2 from by scalar_tac]
    have e : r.val+(UScalar.size UScalarTy.Usize-2)=(r.val-2)+UScalar.size UScalarTy.Usize := by omega
    rw [e,Nat.add_mod]
    simp only [Nat.mod_self,Nat.add_zero,Nat.mod_eq_of_lt (by omega : r.val-2<UScalar.size UScalarTy.Usize)]
  have mul : (Usize.wrapping_mul 2#usize (Usize.wrapping_sub r 2#usize)).val=2*(r.val-2) := by
    rw [Usize.wrapping_mul_val_eq,sub]
    simp only [show (2#usize).val=2 from by scalar_tac]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨sub,mul,?_⟩
  rw [Usize.wrapping_add_val_eq,mul]
  simp only [show (1#usize).val=1 from by scalar_tac]
  exact Nat.mod_eq_of_lt (by omega)

/-- The actual even-constant closure reads precisely its unchanged model index. -/
theorem state_internal_even_closure (r : Usize) (hr0 : 2≤r.val) (hr1 : r.val<9) :
    interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut () r =
      .ok (arrayAt aspis_statement.poseidon2.INTERNAL ⟨2*(r.val-2),by scalar_tac⟩,()) := by
  let i := Usize.wrapping_mul 2#usize (Usize.wrapping_sub r 2#usize)
  have hi : i.val=2*(r.val-2) := (state_internal_constant_offsets r hr0 hr1).2.1
  simp only [interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut,
    lift,bind_ok,← show i=Usize.wrapping_mul 2#usize (Usize.wrapping_sub r 2#usize) from rfl,
    array_index_at aspis_statement.poseidon2.INTERNAL i (by rw [hi]; scalar_tac)]
  have ei : (⟨i.val,by rw [hi]; scalar_tac⟩ : Fin (14#usize).val) =
      ⟨2*(r.val-2),by scalar_tac⟩ := Fin.ext hi
  exact congrArg (fun j : Fin (14#usize).val => Result.ok (arrayAt aspis_statement.poseidon2.INTERNAL j,())) ei

/-- The actual odd-constant closure reads precisely its unchanged model index. -/
theorem state_internal_odd_closure (r : Usize) (hr0 : 2≤r.val) (hr1 : r.val<9) :
    interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut () r =
      .ok (arrayAt aspis_statement.poseidon2.INTERNAL ⟨2*(r.val-2)+1,by scalar_tac⟩,()) := by
  let i := Usize.wrapping_add (Usize.wrapping_mul 2#usize (Usize.wrapping_sub r 2#usize)) 1#usize
  have hi : i.val=2*(r.val-2)+1 := (state_internal_constant_offsets r hr0 hr1).2.2
  simp only [interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut,
    lift,bind_ok,← show i=Usize.wrapping_add (Usize.wrapping_mul 2#usize (Usize.wrapping_sub r 2#usize)) 1#usize from rfl,
    array_index_at aspis_statement.poseidon2.INTERNAL i (by rw [hi]; scalar_tac)]
  have ei : (⟨i.val,by rw [hi]; scalar_tac⟩ : Fin (14#usize).val) =
      ⟨2*(r.val-2)+1,by scalar_tac⟩ := Fin.ext hi
  exact congrArg (fun j : Fin (14#usize).val => Result.ok (arrayAt aspis_statement.poseidon2.INTERNAL j,())) ei

#print axioms state_internal_constant_offsets
#print axioms state_internal_even_closure
#print axioms state_internal_odd_closure
end AspisRefine.Semantic
