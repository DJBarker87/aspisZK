import AspisPoolPlanWorld

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- Explicit caller policy at one pool. The identity is authenticated by
loading that pool's master. The hints are instruction data, not master fields;
requiring them to equal a shared directory's hints is a separate caller
obligation. SdkTypeModels' create_program_address contract alone does not
establish that policy or canonical find_program_address bumps. -/
def DirectoryPolicyAt
    (sharedIdentity localIdentity : solana_pubkey.Pubkey →
      aspis_statement.pool_v1.format.PoolIdentityV1)
    (sharedHints localHints : solana_pubkey.Pubkey → vault.VaultBumpHintsV1)
    (pool : solana_pubkey.Pubkey) : Prop :=
  sharedIdentity pool = localIdentity pool ∧ sharedHints pool = localHints pool

/-- Only the directory at the request's pool is consumed by plan. No agreement
at another pool and no equality of fallback values is needed. -/
theorem fixed_ids_at
    (program pool : solana_pubkey.Pubkey)
    (identity identity' : solana_pubkey.Pubkey → aspis_statement.pool_v1.format.PoolIdentityV1)
    (hints hints' : solana_pubkey.Pubkey → vault.VaultBumpHintsV1)
    (policy : DirectoryPolicyAt identity identity' hints hints' pool) :
    (fixedPoolIds program identity hints).vaultOf pool =
      (fixedPoolIds program identity' hints').vaultOf pool ∧
    (fixedPoolIds program identity hints).authorityOf pool =
      (fixedPoolIds program identity' hints').authorityOf pool ∧
    (fixedPoolIds program identity hints).mintOf pool =
      (fixedPoolIds program identity' hints').mintOf pool ∧
    (fixedPoolIds program identity hints).deploymentOf pool =
      (fixedPoolIds program identity' hints').deploymentOf pool := by
  obtain ⟨hi,hh⟩ := policy
  simp only [fixedPoolIds,hi,hh,and_self]

/-- The shared-directory plan follows under the displayed caller policy.
This discharges transport, not the policy. In particular it does not promote
valid stored bumps to canonical bumps. -/
theorem identity_plan_shared_model
    (findCreate : AspisContracts.SdkAddressDerivation.poolFindCreate)
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (preData : solana_pubkey.Pubkey → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes preData)
    (program pool destination : solana_pubkey.Pubkey)
    (identity localIdentity : solana_pubkey.Pubkey → aspis_statement.pool_v1.format.PoolIdentityV1)
    (hints localHints : solana_pubkey.Pubkey → vault.VaultBumpHintsV1)
    (policy : DirectoryPolicyAt identity localIdentity hints localHints pool)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program pool (localIdentity pool)
      accounts destination amount (some (localHints pool)) = .ok (.Ok p)) :
    AspisPayout.plan (fixedPoolIds program identity hints)
      (identityWithdrawalRequest program pool destination identity hints amount)
      (payoutPlan p).keys (worldOfData preData) = some (payoutPlan p) := by
  obtain ⟨hi,hh⟩ := policy
  have hshared : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program pool (identity pool)
      accounts destination amount (some (hints pool)) = .ok (.Ok p) := by
    simpa only [hi,hh] using h
  exact identity_plan_model findCreate eqContract okAnd preData borrow program pool destination
    identity hints accounts amount p hshared

#print axioms DirectoryPolicyAt
#print axioms fixed_ids_at
#print axioms identity_plan_shared_model
end AspisRefine.Pool
