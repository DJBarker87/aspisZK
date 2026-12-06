import AspisPoolWithdrawalDelta

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

theorem withdrawal_authority_key
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program pool key owner authority : solana_pubkey.Pubkey)
    (executable signer writable empty : Bool) (hints : Option vault.VaultBumpHintsV1)
    (bump : U8)
    (h : vault.withdrawal_vault_authority_v1 program pool key owner executable signer writable empty
      hints = .ok (.Ok (authority,bump))) : authority = key := by
  unfold vault.withdrawal_vault_authority_v1 at h
  accepted_steps h
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    first
    | rfl
    | exact (key_eq_of_ne_false eqContract _ _ (by assumption)).symm

#print axioms withdrawal_authority_key
end AspisRefine.Pool
