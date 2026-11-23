import AspisWithdrawKind46

/-! Round 52. `withdraw_class52` is `withdraw_class46` (AspisWithdrawKind46.lean:26) with the lane counter `n` of the antecedent a parameter instead of 1. Original: `withdraw_class46`: the withdrawal root `WitnessRoot22` is in the kind class of
`TxClass45`. It is `withdraw_inhabitant42` with the vault and destination entry images and owners as extra
hypotheses (`own12`, `own13`, `c12`, `c13`, `unique`), concluding `TxClass45.kind` (with `trace`, `rules`,
`spl` built from `withdraw_shape46`) in place of the `Tx41` inhabitant and the solvency inequality.

The post images `v`, `d` of the Token call are the `TokenImage10` images with amount bytes 0 and 1 and the
entry images those with amount bytes 1 and 0 and the same head bytes, as in `Completed22` and
`PrefixImages21`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix52
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16 AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix42 AspisRefine.BorrowFix44 AspisRefine.BorrowFix45 AspisRefine.BorrowFix46
attribute [local instance] Classical.propDecidable

theorem withdraw_class52 (n : Nat)
    (rowE : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
    (pool token system : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (append : history.RootPageAppendOneV1) (base : account_write.AccountCopyV1)
    (headV headD : Array U8 64#usize)
    (ant : WithdrawAntecedent18 pool token a wire slot rent runtime runtime cells lamports
      (WitnessRoot22 pool a wire cells lamports rest dispatch plan verified marker append
        (TokenImage10 base token headV 0#u8) (TokenImage10 base token headD 1#u8))
      (EntryInstruction22 pool a wire) 1#usize 1#usize n)
    (selected : dispatch.selected_verifier = (a 9).key)
    (planProgram : plan.instruction.program_id = token)
    (unique : Function.Injective (fun i => (a i).key))
    (own12 : (a 12).owner = token) (own13 : (a 13).owner = token)
    (c12 : cells (a 12).data = (TokenImage10 base token headV 1#u8).copied_data.deref)
    (c13 : cells (a 13).data = (TokenImage10 base token headD 0#u8).copied_data.deref)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (fp : solana_pubkey.Pubkey) (prior : U64) (nonce : Option (solana_pubkey.Pubkey × alloc.vec.Vec U8))
    (nonceSystem : ∀ nk d', nonce = some (nk, d') →
      ((WitnessRoot22 pool a wire cells lamports rest dispatch plan verified marker append
        (TokenImage10 base token headV 0#u8) (TokenImage10 base token headD 1#u8)).pre nk).copied_owner = system)
    (initial : account_write.AccountCopyV1) :
    let root := WitnessRoot22 pool a wire cells lamports rest dispatch plan verified marker append
      (TokenImage10 base token headV 0#u8) (TokenImage10 base token headD 1#u8)
    TxClass45 pool token (a 12).key initial (TxOf42 root (Preimage42 root.pre fp prior nonce))
      (Rss42 token root) := by
  intro root
  have tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token := by
    rcases id ant with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, tokenId, -⟩
    exact tokenId
  have verifierNotPool : dispatch.selected_verifier ≠ pool := by
    rw [selected]; exact ant.2.2.2.2.1
  have verifierNotToken : dispatch.selected_verifier ≠ token := by
    rw [selected]; exact ant.2.2.2.2.2.1
  have programsDifferent : pool ≠ token := ant.2.2.2.1
  have tokenNotPool : plan.instruction.program_id ≠ pool := by
    rw [planProgram]; exact fun h => programsDifferent h.symm
  let x := Tx41.withdrawal a wire slot rent runtime runtime cells lamports root (EntryInstruction22 pool a wire)
    1#usize 1#usize n system rowE ant
    (txFacts42 pool token system _ _ (systemTokenRow system token systemId tokenId)
      (preprocess42 system systemId _ fp prior nonce nonceSystem)
      (poolCalls_withdrawRoot42 pool a wire cells lamports rest dispatch plan verified marker append
        (TokenImage10 base token headV 0#u8) (TokenImage10 base token headD 1#u8)
        verifierNotPool tokenNotPool))
  have k1213 : (a 12).key ≠ (a 13).key := fun h => absurd (unique h) (by decide)
  have e12 := entry_at22 a unique cells lamports rest 12
  have e13 := entry_at22 a unique cells lamports rest 13
  have d12 : (InfoCopy10 cells lamports (a 12)).copied_data.deref.val =
      (TokenImage10 base token headV 1#u8).copied_data.deref.val := by
    have := congrArg (fun s => s.val) c12
    simpa [InfoCopy10, alloc.vec.Vec.deref, alloc.vec.Vec.val] using this
  have d13 : (InfoCopy10 cells lamports (a 13)).copied_data.deref.val =
      (TokenImage10 base token headD 0#u8).copied_data.deref.val := by
    have := congrArg (fun s => s.val) c13
    simpa [InfoCopy10, alloc.vec.Vec.deref, alloc.vec.Vec.val] using this
  have pack : ∀ key, transferBytes4 (EntryWorld22 a cells lamports rest key)
      (TokenPost21 a (EntryWorld22 a cells lamports rest) (TokenImage10 base token headV 0#u8)
        (TokenImage10 base token headD 1#u8) key) := by
    intro key
    unfold TokenPost21
    by_cases h12 : key = (a 12).key
    · subst h12
      simp only [if_true]
      rw [e12]
      exact swap_pack46 token base headV 1#u8 0#u8 _ own12 d12
    · by_cases h13 : key = (a 13).key
      · subst h13
        simp only [if_neg h12, if_true]
        rw [e13]
        exact swap_pack46 token base headD 0#u8 1#u8 _ own13 d13
      · simp only [if_neg h12, if_neg h13]
        exact ⟨rfl, Or.inl rfl⟩
  obtain ⟨writes, exec, trace, rules, spl⟩ := withdraw_shape46 pool token programsDifferent
    (EntryInstruction22 pool a wire) (VerifierInstruction18 a dispatch) plan.instruction rfl
    verifierNotPool verifierNotToken planProgram
    (Entry18 a) (VerifierInfos18 a) (Settlement18 a) [(a 14).key]
    _ _ _ _ _ _
    (splice_owner_row45 pool _ _ _ _ _) (splice_owner_row45 pool _ _ _ _ _)
    (splice_owner_row45 pool _ _ _ _ _) (splice_owner_row45 pool _ _ _ _ _) pack
  exact TxClass45.kind x rfl writes exec trace rules spl

#print axioms withdraw_class52
end AspisRefine.BorrowFix52
end
