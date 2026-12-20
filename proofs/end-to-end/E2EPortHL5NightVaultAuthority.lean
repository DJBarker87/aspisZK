import E2EPortHL5NightVaultReached
import contracts.SdkAddressDerivation_poolFind10

set_option autoImplicit false

namespace AspisE2E.PortH.L5.Sat.Nine.Input
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2 AspisE2E.F16Audit

variable {n : Nine} {x : Input n}

/-- The sole seed group in the fresh-vault call derives its target from the
same master bytes and bump used by the translated address lookup. -/
theorem fresh_vault_seed_authority
    (find : AspisContracts.SdkAddressDerivation.poolFind10) {bump : U8}
    (addr : vault.pool_v1_native_vault_address n.pool x.plan.expected_master =
      .ok (x.va.key, bump)) :
    let seeds := seedArgs (vaultSeeds x.masterRef bump)
    seeds.val = [vaultSeeds x.masterRef bump] ∧
    solana_pubkey.Pubkey.create_program_address (vaultSeeds x.masterRef bump) n.pool =
      .ok (.Ok x.va.key) := by
  unfold vault.pool_v1_native_vault_address at addr
  rw [x.refRead, bind_ok] at addr
  simp only [lift, bind_ok] at addr
  refine ⟨?_, find _ _ _ _ addr _ ?_⟩
  · simp [seedArgs, Array.to_slice, Array.make]
  · simp [vaultSeeds, Array.to_slice, Array.make]

/-- For the selected instruction, the two writable signer metas name the
payer and the derived vault. The payer is already a signer in the entry
view. -/
theorem fresh_vault_signer_requests (bytes : alloc.vec.Vec U8) :
    (n.batch.vaultIx x.va.key bytes).accounts.val =
      [⟨x.pa.key, true, true⟩, ⟨x.va.key, true, true⟩] ∧
    x.pa.is_signer = true := by
  refine ⟨?_, x.paFlags.paSig⟩
  simp [Batch.vaultIx, alloc.vec.Vec.from_val, x.paKey]
  rfl

#print axioms fresh_vault_seed_authority
#print axioms fresh_vault_signer_requests

end AspisE2E.PortH.L5.Sat.Nine.Input
