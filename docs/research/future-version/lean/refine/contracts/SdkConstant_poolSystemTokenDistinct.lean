import AspisX2.Funs

namespace AspisX2
open Aeneas Aeneas.Std

/-- SdkConstant: System id and the pinned legacy Tokenkeg id are distinct. -/
def _root_.AspisContracts.SdkConstant.poolSystemTokenDistinct : Prop :=
  ∀ system token, solana_sdk_ids.system_program.id = .ok system →
    vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token → system ≠ token

end AspisX2
