import CompilerRowEmptyRow34
import I3MapIdentitySpecialization
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

/-- (R2) The emitted `digest` of the copy builder is, term for term, `Array::map` with the instance
`P.Insts.CoreOpsFunctionFnMutTupleU32M31` and the callback `M31.constructor`, the same call that `empty_root` makes. -/
theorem digest_is_empty_root_map35 (a : Array U32 8#usize) :
    aspis_statement.pool_v1.pair_forest_copy_builder.digest a =
      core.array.Array.map P.Insts.CoreOpsFunctionFnMutTupleU32M31 a aspis_core.field.M31.constructor := by
  unfold aspis_statement.pool_v1.pair_forest_copy_builder.digest
  rfl

/-- The adopted row `StdArrayMapIdentityM31` (owner item 16), at the `digest` instantiation, gives the
projection form `StdArrayMapEmptyRoot34`: there is NO new row. -/
theorem empty_root_row_of_identity35 (row : I2.StdArrayMapIdentityM31) : StdArrayMapEmptyRoot34 := by
  intro a output h i
  have hd : aspis_statement.pool_v1.pair_forest_copy_builder.digest a = ok output := by
    rw [digest_is_empty_root_map35]; exact h
  have hv := row a output hd
  have heq : output = a := by
    apply Aeneas.Std.Array.ext
    exact hv
  rw [heq]

/-- `empty_root_readback` on the adopted row alone. -/
theorem empty_root_readback_identity35 (row : I2.StdArrayMapIdentityM31) (level : Usize)
    (output : Array aspis_core.field.M31 8#usize)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root level=ok output) :
    (∀ q ∈ output.val, CanonM31 q) ∧ ∀ i : Fin 8, output[i.val]! =(publicEmptyTable[level.val]!)[i.val]! :=
  empty_root_readback_specific34 (empty_root_row_of_identity35 row) level output success

#print axioms empty_root_row_of_identity35
#print axioms empty_root_readback_identity35
end I3
