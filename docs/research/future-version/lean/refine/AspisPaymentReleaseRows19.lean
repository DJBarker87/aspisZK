import AspisPoolDirectoryScope
import AspisPaymentRuntimeTargets

set_option autoImplicit false
namespace AspisRefine.Payment.Targets
open Aeneas Aeneas.Std

/-- Canonical addresses computed by the PIN source's find_program_address
helpers. This is an address property, not DirectoryPolicyAt or payment. -/
def CanonicalVault19 (program pool vault authority : solana_pubkey.Pubkey) : Prop :=
  ∃ vaultBump authorityBump,
    AspisX2.vault.pool_v1_vault_token_account_address program pool = .ok (vault,vaultBump) ∧
    AspisX2.vault.pool_v1_vault_authority_address program pool = .ok (authority,authorityBump)

/-- PoolHistoryCanonical, creation part. `deployed` ranges over EVERY image
that has ever run at this Pool id. `creates` describes those images' creation
behaviour, not just calls in the current instruction or only the pin image. -/
def PoolHistoryCreation19
    (program : solana_pubkey.Pubkey) (deployed : String → Prop)
    (creates : String → solana_pubkey.Pubkey → solana_pubkey.Pubkey → solana_pubkey.Pubkey → Prop) : Prop :=
  ∀ image, deployed image → ∀ pool vault authority, creates image pool vault authority →
    CanonicalVault19 program pool vault authority

/-- Separate history part: no deployed image changes an initialized vault's
recorded authority. SDK/SPL authority preservation is not proved here. -/
def PoolHistoryAuthority19 (deployed : String → Prop)
    (changes : String → solana_pubkey.Pubkey → solana_pubkey.Pubkey → solana_pubkey.Pubkey → Prop) : Prop :=
  ∀ image, deployed image → ∀ vault old new, changes image vault old new → new = old

/-- Separate initial-state part, excluding noncanonical initialized vaults
before the recorded creation history. This is not supplied by today's ELF. -/
def PoolHistoryPrestate19 (program : solana_pubkey.Pubkey)
    (preexists : solana_pubkey.Pubkey → solana_pubkey.Pubkey → solana_pubkey.Pubkey → Prop) : Prop :=
  ∀ pool vault authority, preexists pool vault authority → CanonicalVault19 program pool vault authority

/-- PoolUpgradeAuthority remains a trust row. This is separate from the
VERIFIER's V2 registry NONE check, which was proved in Round 18. -/
def PoolUpgradeAuthority19
    (authorityAt : solana_pubkey.Pubkey → U64 → Option solana_pubkey.Pubkey)
    (trusted : solana_pubkey.Pubkey → Bool) (program : solana_pubkey.Pubkey) : Prop :=
  ∀ slot, authorityAt program slot = none ∨
    ∃ key, authorityAt program slot = some key ∧ trusted key = true

/-- PIN Pool deployment item; distinct from the frozen devnet image. -/
def PoolImageAt19 (imageHash : solana_pubkey.Pubkey → U64 → String)
    (program : solana_pubkey.Pubkey) (slot : U64) : Prop :=
  imageHash program slot = "ef97f4f224d8ab2c654f94b4e5718e5ab01fc6f5a8109e345809c63af72d6a3e"

#print axioms CanonicalVault19
#print axioms PoolHistoryCreation19
#print axioms PoolHistoryAuthority19
#print axioms PoolHistoryPrestate19
#print axioms PoolUpgradeAuthority19
#print axioms PoolImageAt19
end AspisRefine.Payment.Targets
