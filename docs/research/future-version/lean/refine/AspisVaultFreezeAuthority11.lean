import AspisVaultNonPool11

/-! Persistence of None for an existing initialized legacy mint. This is a
second projection of SPL-LEGACY-EXEC21: SetAuthority(FreezeAccount) may replace
Some with another authority or None, but None returns MintCannotFreeze and
cannot be re-enabled. Other instructions do not install a freeze authority.
This does not assume a deployment observation; the caller supplies its actual
mint observation and threaded mint history, from the complete faithful trace.
Reference processor.rs process_set_authority, AuthorityType::FreezeAccount.
-/
noncomputable section
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Pool.VaultConfig.Split11

/-- Actual post-mint authority interpretation on the SAME occurrences. -/
def _root_.AspisContracts.SPL_LEGACY_EXEC21.freezeAuthorityNone11
    (events : List Step11) (mintAfter : Step11 → Option solana_pubkey.Pubkey) : Prop :=
  ∀ e ∈ events, e.freezeAuthority = none → mintAfter e = none

end AspisX2
namespace AspisRefine.Pool.VaultConfig.NonPool11
open Aeneas Aeneas.Std AspisX2 Primitive3 Split11

/-- Thread the matching mint's observed authority, separately from vault bytes.
This is observation identity, not an assumption of authority persistence. -/
def MintHistory11 (mintAfter : Step11 → Option solana_pubkey.Pubkey) :
    List Step11 → Option solana_pubkey.Pubkey → Prop
  | [], _ => True
  | e :: es, authority => e.freezeAuthority = authority ∧ MintHistory11 mintAfter es (mintAfter e)

theorem mint_none_persists11 (events : List Step11)
    (mintAfter : Step11 → Option solana_pubkey.Pubkey)
    (splMint : AspisContracts.SPL_LEGACY_EXEC21.freezeAuthorityNone11 events mintAfter)
    (history : MintHistory11 mintAfter events none) :
    ∀ e ∈ events, e.freezeAuthority = none := by
  induction events with
  | nil => simp
  | cons e es ih =>
    obtain ⟨first,tail⟩ := history
    have post := splMint e List.mem_cons_self first
    rw [post] at tail
    have rest := ih (fun x mem => splMint x (List.mem_cons_of_mem _ mem)) tail
    intro x member
    rcases List.mem_cons.mp member with same | later
    · simpa only [same] using first
    · exact rest x later

/-- Initial None suffices; no 'None at every step' assumption is added.
The deployment observation and matching mint history are supplied, not claimed
measured here. Custody and FREEZE remain separate endpoint conclusions. -/
theorem nonPool_root_initial_none11 (root token mint pool pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (events : List Step11)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
    (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
    (origins : AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11 root pool pda events)
    (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
    (nonPool : root ≠ pool) (ordinary : ∀ e ∈ events, e.ordinaryVaultAuthority = true)
    (before after : account_write.AccountCopyV1) (thread : Thread11 events before after)
    (entry : custodyConfigurationBytes before = custodyConfigurationBytes initial)
    (live : Live11 before) (mintAfter : Step11 → Option solana_pubkey.Pubkey)
    (splMint : AspisContracts.SPL_LEGACY_EXEC21.freezeAuthorityNone11 events mintAfter)
    (history : MintHistory11 mintAfter events none) :
    custodyConfigurationBytes after = custodyConfigurationBytes initial ∧
    stateByte11 after = stateByte11 before := by
  exact nonPool_root_none11 root token mint pool pda initial events spl runtime origins
    initialization canonical nonPool ordinary before after thread entry live
    (mint_none_persists11 events mintAfter splMint history)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @mint_none_persists11
#check @nonPool_root_initial_none11
#print axioms mint_none_persists11
#print axioms nonPool_root_initial_none11
end AspisRefine.Pool.VaultConfig.NonPool11
end
