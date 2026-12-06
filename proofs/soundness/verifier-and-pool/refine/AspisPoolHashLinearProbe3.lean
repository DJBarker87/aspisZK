import AspisPoolHashMatProbe3
import AspisPoolHashLinearCell3
/-! A bounded nonzero linear-helper certificate using symbolic matrix semantics. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1
@[local step] theorem numeric_get3 {N : Usize} (state : Array U32 N) (i : Usize)
    (bound : i.val < N.val) : Array.index_usize state i
      ⦃ fun out => out = state.val[i.val]'(by simpa using bound) ⦄ :=
  Array.index_usize_spec state i (by simpa using bound)
attribute [local step] linear_put_exact3 reduce_exact3 mat_exact3
set_option maxRecDepth 4000 in
 theorem linear_probe3 : aspis_statement.poseidon2.external_linear_lazy
  (Array.make 16#usize [736660429#u32,1074178728#u32,1451789699#u32,939883807#u32,692585440#u32,1640685314#u32,899947175#u32,1969658055#u32,275460380#u32,1544665175#u32,2095855039#u32,1640914777#u32,1008203663#u32,528313886#u32,409763953#u32,1635569433#u32]) = .ok (Array.make 16#usize [1413039620#u32,424771284#u32,357939999#u32,264476178#u32,1354857477#u32,887956143#u32,718525645#u32,58980122#u32,1099711526#u32,1390287472#u32,1610966340#u32,1397489758#u32,2119675089#u32,1469160516#u32,86623777#u32,882586544#u32]) := by
  have hs : aspis_statement.poseidon2.external_linear_lazy
    (Array.make 16#usize [736660429#u32,1074178728#u32,1451789699#u32,939883807#u32,692585440#u32,1640685314#u32,899947175#u32,1969658055#u32,275460380#u32,1544665175#u32,2095855039#u32,1640914777#u32,1008203663#u32,528313886#u32,409763953#u32,1635569433#u32]) ⦃ fun out => out = (Array.make 16#usize [1413039620#u32,424771284#u32,357939999#u32,264476178#u32,1354857477#u32,887956143#u32,718525645#u32,58980122#u32,1099711526#u32,1390287472#u32,1610966340#u32,1397489758#u32,2119675089#u32,1469160516#u32,86623777#u32,882586544#u32]) ⦄ := by
    unfold aspis_statement.poseidon2.external_linear_lazy
    simp [Array.index_usize,lift,bind_ok,mat_probe_0_3,mat_probe_1_3,mat_probe_2_3,mat_probe_3_3]
    step*
    all_goals try (norm_num [Canon,matResult3,modWord3])
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [Array.set_val_eq,Array.make_val,UScalar.ofNatCore_val_eq,matResult3,modWord3]
    all_goals try simp only [List.set_cons_zero,List.set_cons_succ,List.cons.injEq,and_true]
    all_goals repeat' apply And.intro
    all_goals apply UScalar.eq_of_val_eq
    all_goals norm_num [U64.wrapping_add_val_eq,UScalar.cast_val_eq,UScalar.ofNatCore_val_eq,
      U64.size,U64.numBits,UScalar.size,UScalarTy.numBits] at *
    all_goals omega
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he
#print axioms numeric_get3
#print axioms linear_probe3
end AspisRefine.PoolHash3
end
