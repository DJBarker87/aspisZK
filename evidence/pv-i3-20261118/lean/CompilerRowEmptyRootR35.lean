import CompilerRowMapRows35b
import I3EmptyRootEquality
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

/-- `I3.empty_root_readback` with the generic row replaced by the adopted-row bundle (only `identity` is used). -/
theorem empty_root_readback_r35 (rows : MapRows35) (level : Usize)
    (output : Array aspis_core.field.M31 8#usize)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root level=ok output) :
    (∀ q ∈ output.val, CanonM31 q) ∧ ∀ i : Fin 8, output[i.val]! =(publicEmptyTable[level.val]!)[i.val]! :=
  empty_root_readback_identity35 rows.identity level output success

/-- `I3.empty_root_eq` on the adopted-row bundle. -/
theorem empty_root_eq_r35 (rows : MapRows35) (level : Usize)
    (output : Array aspis_core.field.M31 8#usize)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root level=ok output) :
    output=publicEmptyTable[level.val]! :=
  array_eq_of_reads _ _ (empty_root_readback_r35 rows level output success).2

#print axioms empty_root_eq_r35
end I3
