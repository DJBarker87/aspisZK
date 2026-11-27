import AspisVaultCustodyBytes11

noncomputable section
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Pool.VaultConfig.Split11
/-- SPL-LEGACY-EXEC21 projection on an existing canonical, non-native, clean
vault (possibly frozen): Token either packs only amount/state, with state
changes restricted to freeze/thaw, or validates the vault owner signer for an
authority/delegate/close/reinitialization effect. The base is deployment checked
by round 1; the input's custody equality retains that domain through induction.
This is a contract on decoded occurrences, NOT a proof of deployed execution. -/
def _root_.AspisContracts.SPL_LEGACY_EXEC21.custodySplit11
    (token mint pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (events : List Step11) : Prop :=
  Initial11 token mint pda initial →
  ∀ e ∈ events, e.program = token → e.ordinaryVaultAuthority = true → Live11 e.before →
    custodyConfigurationBytes e.before = custodyConfigurationBytes initial →
    (PackedEffect11 e.before e.after ∧
      (stateByte11 e.after = stateByte11 e.before ∨ FreezeInstruction11 token mint e)) ∨
    pda ∈ e.signers


/-- RUNTIME-CUSTODY21 projection. Foreign programs cannot change a live
Token-owned vault's owner/data. A canonical off-curve Pool PDA signer at a
callee has a Pool ancestor; inherited/forwarded privilege is INCLUDED.
No exclusion from the top-level program alone is asserted. -/
def _root_.AspisContracts.RUNTIME_CUSTODY21.custodySplit11
    (token pool pda : solana_pubkey.Pubkey) (events : List Step11) : Prop :=
  Canonical11 pool pda →
  (∀ e ∈ events, e.before.copied_owner = token → e.program ≠ token →
    e.after.copied_owner = e.before.copied_owner ∧
    e.after.copied_data.deref.val = e.before.copied_data.deref.val) ∧
  (∀ e ∈ events, pda ∈ e.signers → pool ∈ e.ancestors)



end AspisX2
end
