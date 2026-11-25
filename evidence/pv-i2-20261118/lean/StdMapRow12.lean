import StorageAttachment
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder

/-- DRAFT: only the reached U32-to-M31 digest instantiation, on success. -/
def StdArrayMapIdentityM31
    (mapped : Aeneas.Std.Array U32 8#usize → Result (Aeneas.Std.Array aspis_core.field.M31 8#usize) := digest) : Prop :=
  ∀ input output, mapped input = ok output → output.val = input.val

theorem stdArrayMapIdentityM31_model : StdArrayMapIdentityM31 (fun input => ok input) := by
  intro input output h
  cases Result.ok_injective h
  rfl

#print axioms stdArrayMapIdentityM31_model
end I2
