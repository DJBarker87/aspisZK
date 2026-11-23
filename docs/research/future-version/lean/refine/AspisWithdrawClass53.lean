import AspisWithdrawKind52
import AspisWithdrawClass46
import AspisKindWitness51
import AspisTx49
import AspisWeak24_49

/-! Round 53, part 2c. The withdrawal kind in the class `kind` of `TxClass51`.

`withdraw_weak53`: `WithdrawAntecedent18` implies `WithdrawAntecedent18w` (the conjunct `NonNative3 token V` gives `NonNativeShape48` and `Live11`, state byte 1 being
live; the proof is that of `weak_of_full16`, AspisWeakDeposit49.lean:62).
`withdraw_shape53` is `withdraw_shape46` (AspisWithdrawClass46.lean:42) with two changes in the conclusion, as `owned_shape51` (AspisKindWitness51.lean:63) is
`deposit_shape45` with them: the Token clause is `tag12Packs47` in place of `transferPacks45`, and the constructed `exec` also satisfies row F (`frozenRefuses49`) at its
admitted calls, given that the Token call's decoded transfer or burn touches no frozen image of the pre-state (`hFt`, `hFb`).
`withdraw_class53` is `withdraw_class52` (AspisWithdrawKind52.lean:26) concluding `TxClass51` for every `initial`, with the Token instruction the one-unit TransferChecked of the plan
(`planIx`, the shape of `Plan21`); the entry images of the vault and the destination are the `TokenImage10` images of `c12`, `c13` (state byte 1 and 0), so neither is frozen
(`entry_notFrozen51`). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix53
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix2 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16 AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix42 AspisRefine.BorrowFix44 AspisRefine.BorrowFix45 AspisRefine.BorrowFix46
open AspisRefine.BorrowFix48 AspisRefine.BorrowFix49 AspisRefine.BorrowFix51
attribute [local instance] Classical.propDecidable

theorem withdraw_weak53 {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
    {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
    {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
    {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n) :
    AspisRefine.BorrowFix24.WithdrawAntecedent18w pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n := by
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩
  obtain ⟨o, l, s, nat⟩ := nonnative
  refine ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,⟨⟨o, l, nat⟩, Or.inl ?_⟩,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩
  simp only [stateByte11, List.head?_drop]
  exact s

theorem withdraw_shape53 (pool token : solana_pubkey.Pubkey) (different : pool ≠ token)
    (entryIx vIx tokIx : solana_instruction.Instruction) (hE : entryIx.program_id = pool)
    (hV : vIx.program_id ≠ pool) (hVT : vIx.program_id ≠ token) (hT : tokIx.program_id = token)
    (infos infosV infosT : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (b c w1 w2 w3 w4 : PhysicalAccountState)
    (own1 : OwnerRow44 pool c w1) (own2 : OwnerRow44 pool w1 w2) (own3 : OwnerRow44 pool w2 w3)
    (own4 : OwnerRow44 pool w3 w4)
    (hFt : ∀ (anc : List solana_pubkey.Pubkey) (sd d : solana_pubkey.Pubkey) (n : Nat),
      instructionOp3 (tokIx, anc) = some (AmountOp3.transfer sd d n) →
      ¬ FrozenAccount48 token (b sd) ∧ ¬ FrozenAccount48 token (b d))
    (hFb : ∀ (anc : List solana_pubkey.Pubkey) (sd : solana_pubkey.Pubkey) (n : Nat),
      instructionOp3 (tokIx, anc) = some (AmountOp3.burn sd n) → ¬ FrozenAccount48 token (b sd))
    (pack : ∀ key, transferBytes4 (b key) (c key)) :
    ∃ (writes : Writes6) (exec : Exec6),
      Raw6 writes exec (Execution21.call entryIx infos [] b w4 true
        (.seq (.call vIx infosV [] b b true (.atom b b))
          (.seq (.call tokIx infosT signers b c true (.atom b c))
            (.seq (.atom c w1) (.seq (.atom w1 w2) (.seq (.atom w2 w3) (.atom w3 w4))))))) ∧
      PoolRules45 token pool (Execution21.call entryIx infos [] b w4 true
        (.seq (.call vIx infosV [] b b true (.atom b b))
          (.seq (.call tokIx infosT signers b c true (.atom b c))
            (.seq (.atom c w1) (.seq (.atom w1 w2) (.seq (.atom w2 w3) (.atom w3 w4))))))) ∧
      AspisContracts.SPL_LEGACY_EXEC21.tag12Packs47 exec token ∧
      AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token := by
  have hET : entryIx ≠ tokIx := by
    intro h; apply different; rw [← hE, h, hT]
  have hEV : entryIx ≠ vIx := by
    intro h; apply hV; rw [← h, hE]
  have hVTi : vIx ≠ tokIx := by
    intro h; apply hVT; rw [h, hT]
  have hTE : tokIx ≠ entryIx := fun h => hET h.symm
  have hVE : vIx ≠ entryIx := fun h => hEV h.symm
  have hTV : tokIx ≠ vIx := fun h => hVTi h.symm
  let exec : Exec6 := fun ix st =>
    if ix = tokIx ∧ st = b then some c else if ix = vIx ∧ st = b then some b
    else if ix = entryIx ∧ st = b then some w4 else none
  refine ⟨fun _ _ => True, exec, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, rfl, ?_⟩
    · simp [Invoke6, exec, hET, hEV]
    · simp [Execution21.Valid, Invoke6, exec, Execution21.post, Execution21.pre, hVTi, hTV, hVE, hTE]
    · simp [Execution21.post]
  · intro _
    simp only [PoolRules45, hE]
    refine ⟨?_, fun h => absurd hT h, own1, own2, own3, own4⟩
    intro _
    intro key h
    exact absurd rfl h
  · intro mint pda initial init ix b' a' key hex hprog _ live _
    simp only [exec] at hex
    split_ifs at hex with h1 h2 h3
    · injection hex with hex
      obtain ⟨hix, hb⟩ := h1
      subst hb
      subst hex
      exact ⟨live_len45 _ live, pack key⟩
    · obtain ⟨hix, _⟩ := h2
      rw [hix] at hprog
      exact absurd hprog hVT
    · obtain ⟨hix, _⟩ := h3
      rw [hix, hE] at hprog
      exact absurd hprog different
  · intro r before after sd d n hprog hex
    obtain ⟨ix, anc⟩ := r
    simp only [exec] at hex
    split_ifs at hex with h1 h2 h3
    · obtain ⟨hix, hb⟩ := h1
      subst hix hb
      exact ⟨fun h => hFt anc sd d n h, fun h => hFb anc sd n h⟩
    · obtain ⟨hix, _⟩ := h2
      have : ix.program_id = token := hprog
      rw [hix] at this
      exact absurd this hVT
    · obtain ⟨hix, _⟩ := h3
      have : ix.program_id = token := hprog
      rw [hix, hE] at this
      exact absurd this different

theorem withdraw_class53 (n : Nat)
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
    (planIx : plan.instruction = transferOne2 token (a 12).key (a 11).key (a 13).key (a 14).key)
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
    TxClass51 pool token (a 12).key initial (TxOf42 root (Preimage42 root.pre fp prior nonce))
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
  let x := Tx49.withdrawal a wire slot rent runtime runtime cells lamports root (EntryInstruction22 pool a wire)
    1#usize 1#usize n system rowE (withdraw_weak53 ant)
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
  have hFt : ∀ (anc : List solana_pubkey.Pubkey) (sd d : solana_pubkey.Pubkey) (m : Nat),
      instructionOp3 (plan.instruction, anc) = some (AmountOp3.transfer sd d m) →
      ¬ FrozenAccount48 token (EntryWorld22 a cells lamports rest sd) ∧
        ¬ FrozenAccount48 token (EntryWorld22 a cells lamports rest d) := by
    intro anc sd d m h
    rw [planIx, decode_in45] at h
    injection h with h
    injection h with h1 h2 h3
    subst h1 h2
    exact ⟨entry_notFrozen51 token (a 12) cells lamports base headV 1#u8 _ _ e12 c12,
      entry_notFrozen51 token (a 13) cells lamports base headD 0#u8 _ _ e13 c13⟩
  have hFb : ∀ (anc : List solana_pubkey.Pubkey) (sd : solana_pubkey.Pubkey) (m : Nat),
      instructionOp3 (plan.instruction, anc) = some (AmountOp3.burn sd m) →
      ¬ FrozenAccount48 token (EntryWorld22 a cells lamports rest sd) := by
    intro anc sd m h
    rw [planIx, decode_in45] at h
    cases h
  obtain ⟨writes, exec, trace, rules, spl, rowF⟩ := withdraw_shape53 pool token programsDifferent
    (EntryInstruction22 pool a wire) (VerifierInstruction18 a dispatch) plan.instruction rfl
    verifierNotPool verifierNotToken planProgram
    (Entry18 a) (VerifierInfos18 a) (Settlement18 a) [(a 14).key]
    _ _ _ _ _ _
    (splice_owner_row45 pool _ _ _ _ _) (splice_owner_row45 pool _ _ _ _ _)
    (splice_owner_row45 pool _ _ _ _ _) (splice_owner_row45 pool _ _ _ _ _) hFt hFb pack
  exact TxClass51.kind x rfl writes exec rowF trace rules spl

#print axioms withdraw_weak53
#print axioms withdraw_shape53
#print axioms withdraw_class53
end AspisRefine.BorrowFix53
end
