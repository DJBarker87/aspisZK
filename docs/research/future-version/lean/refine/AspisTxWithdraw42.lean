import AspisTxPreimage42
import AspisTxKind42
import AspisWithdrawLayer2Plug25

/-! Round 42, kind 5, shared builder. For the witness root `WitnessRoot22` of the withdrawal (both
registry branches use the same root constructor): the tree holds exactly one Pool call when the
selected verifier and the Token plan instruction are not addressed to the Pool, and from the
withdrawal antecedent on that root, the System program identity and the adopted row
`poolSystemTokenDistinct`, the committed one-root transaction with its fee-and-nonce preimage is
inhabited by a `Tx41.withdrawal` (row E as a premise), and `layer2_all_kinds41` applies. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix42
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected
open AspisRefine.Payment AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix41
attribute [local instance] Classical.propDecidable

/-- The withdrawal witness root contains exactly one Pool call: the entry; the verifier call and
the Token call are addressed elsewhere. -/
theorem poolCalls_withdrawRoot42 (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (wire : Slice U8) (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (append : history.RootPageAppendOneV1) (v d : account_write.AccountCopyV1)
    (verifierNotPool : dispatch.selected_verifier ≠ pool) (tokenNotPool : plan.instruction.program_id ≠ pool) :
    AspisRefine.BorrowFix11.PoolCalls11 pool
      (WitnessRoot22 pool a wire cells lamports rest dispatch plan verified marker append v d) = 1 := by
  simp [WitnessRoot22, Body18, AspisRefine.BorrowFix11.PoolCalls11, EntryInstruction22, VerifierInstruction18,
    verifierNotPool, tokenNotPool]

/-- The transaction-level inhabitant for a withdrawal whose root is `WitnessRoot22`. -/
theorem withdraw_inhabitant42
    (rowE : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
    (pool token system : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (append : history.RootPageAppendOneV1) (v d : account_write.AccountCopyV1)
    (ant : WithdrawAntecedent18 pool token a wire slot rent runtime runtime cells lamports
      (WitnessRoot22 pool a wire cells lamports rest dispatch plan verified marker append v d)
      (EntryInstruction22 pool a wire) 1#usize 1#usize 1)
    (selected : dispatch.selected_verifier = (a 9).key)
    (planProgram : plan.instruction.program_id = token)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (fp : solana_pubkey.Pubkey) (prior : U64) (nonce : Option (solana_pubkey.Pubkey × alloc.vec.Vec U8))
    (nonceSystem : ∀ nk d', nonce = some (nk, d') →
      ((WitnessRoot22 pool a wire cells lamports rest dispatch plan verified marker append v d).pre nk).copied_owner
        = system) :
    let root := WitnessRoot22 pool a wire cells lamports rest dispatch plan verified marker append v d
    ∃ x : Tx41 pool token (TxOf42 root (Preimage42 root.pre fp prior nonce)) (Rss42 token root),
      x.kind42 = 5 ∧ x.vault = (a 12).key ∧
      PhysicalTransaction pool token (a 12).key (TxOf42 root (Preimage42 root.pre fp prior nonce))
        (Rss42 token root) ∧
      SolvencyConclusion4 pool token (a 12).key [Rss42 token root]
        (TxOf42 root (Preimage42 root.pre fp prior nonce)).1.before
        (TxOf42 root (Preimage42 root.pre fp prior nonce)).1.after := by
  intro root
  have tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token := by
    rcases id ant with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, tokenId, -⟩
    exact tokenId
  have verifierNotPool : dispatch.selected_verifier ≠ pool := by
    rw [selected]; exact ant.2.2.2.2.1
  have programsDifferent : pool ≠ token := ant.2.2.2.1
  have tokenNotPool : plan.instruction.program_id ≠ pool := by
    rw [planProgram]; exact fun h => programsDifferent h.symm
  let x := Tx41.withdrawal a wire slot rent runtime runtime cells lamports root (EntryInstruction22 pool a wire)
    1#usize 1#usize 1 system rowE ant
    (txFacts42 pool token system _ _ (systemTokenRow system token systemId tokenId)
      (preprocess42 system systemId _ fp prior nonce nonceSystem)
      (poolCalls_withdrawRoot42 pool a wire cells lamports rest dispatch plan verified marker append v d
        verifierNotPool tokenNotPool))
  exact ⟨x, rfl, rfl, (layer2_all_kinds41 x).1, (layer2_all_kinds41 x).2⟩

#print axioms poolCalls_withdrawRoot42
#print axioms withdraw_inhabitant42
end AspisRefine.BorrowFix42
end
