import AspisVaultCustodyBytes11

noncomputable section
namespace AspisRefine.Pool.VaultConfig.Split11
open Aeneas Aeneas.Std AspisX2 Primitive3 FreezeGap10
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


#check AspisContracts.RUNTIME_CUSTODY21.custodySplit11

end AspisRefine.Pool.VaultConfig.Split11
end
