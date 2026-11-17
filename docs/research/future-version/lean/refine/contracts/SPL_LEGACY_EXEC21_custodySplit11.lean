import AspisVaultCustodyBytes11

noncomputable section
namespace AspisRefine.Pool.VaultConfig.Split11
open Aeneas Aeneas.Std AspisX2 Primitive3 FreezeGap10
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
  ∀ e ∈ events, e.program = token → Live11 e.before →
    custodyConfigurationBytes e.before = custodyConfigurationBytes initial →
    (PackedEffect11 e.before e.after ∧
      (stateByte11 e.after = stateByte11 e.before ∨ FreezeInstruction11 token mint e)) ∨
    pda ∈ e.signers


#check AspisContracts.SPL_LEGACY_EXEC21.custodySplit11

end AspisRefine.Pool.VaultConfig.Split11
end
