import AspisOwnedShape46
import AspisGenesisClass46
import AspisTokenKinds51
import AspisWeak29_49

/-! Round 51, part 3f. A Pool kind in the class `kind` of `TxClass51`: FreshGenesis with a program-owned page.

`owned_shape51` is `owned_shape46` (AspisOwnedShape46.lean:77) with two additional hypotheses and two changes of conclusion:
the execution relation `exec` it constructs (it admits exactly the Token call from `b` and the entry call from `b`) now also
satisfies row F (`frozenRefuses49`) at its admitted calls, given that the Token call's decoded transfer or burn does not touch
a frozen image of `b` (`hFt`, `hFb`); and its Token clause is `tag12Packs47` (the clause of `TxClass47`/`TxClass51`) in place of
`transferPacks45`.
`entry_notFrozen51`: an entry-world image that is the copy of an account whose cell holds a `TokenImage10` image (state byte 1)
is not frozen.
`tx_class51_genesisOwned` takes exactly the hypotheses of `tx_class46_genesisOwned` (AspisGenesisClass46.lean:24) and, in place of
`TxClass45`, concludes `TxClass51` for every `initial`: the round 42 genesis transaction is in the kind class with the weak
antecedent (`Antecedent29w`, from `Antecedent29` by `weak_of_full26`), `rowF` for its constructed `exec`, the trace, the rules
and `tag12Packs47`. The Token call of that transaction is the `Plan14` transfer (decoded by `decode_in45`) between the
entry images of source (state byte 1) and vault (state byte 1), neither frozen. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix51
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17 AspisRefine.BorrowFix29
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Primitive3
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix42 AspisRefine.BorrowFix44 AspisRefine.BorrowFix45 AspisRefine.BorrowFix46
open AspisRefine.BorrowFix48 AspisRefine.BorrowFix49 AspisRefine.BorrowFix2
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.BorrowFix28
attribute [local instance] Classical.propDecidable

theorem entry_notFrozen51 (token : solana_pubkey.Pubkey) (info : solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1)
    (head : Array U8 64#usize) (n : U8) (before : PhysicalAccountState) (key : solana_pubkey.Pubkey)
    (hk : before key = InfoCopy10 cells lamports info)
    (c : cells info.data = (TokenImage10 base token head n).copied_data.deref) :
    ¬ FrozenAccount48 token (before key) := by
  intro h
  rw [hk] at h
  have hb : (InfoCopy10 cells lamports info).copied_data.deref.val =
      (TokenImage10 base token head n).copied_data.deref.val := by
    have := congrArg (fun s => s.val) c
    simpa [InfoCopy10, alloc.vec.Vec.deref, alloc.vec.Vec.val] using this
  have nn := (token_image_amount10 base token head n).1
  have h1 := nn.2.2.1
  have h2 := h.2.2
  rw [hb, List.head?_drop] at h2
  rw [h1] at h2
  simp at h2

theorem owned_shape51 (pool token : solana_pubkey.Pubkey) (different : pool ≠ token)
    (entryIx tokIx : solana_instruction.Instruction) (hE : entryIx.program_id = pool)
    (hT : tokIx.program_id = token)
    (infos infos2 : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (b c w1 w2 : PhysicalAccountState)
    (own1 : OwnerRow44 pool c w1) (own2 : OwnerRow44 pool w1 w2)
    (hFt : ∀ (anc : List solana_pubkey.Pubkey) (sd d : solana_pubkey.Pubkey) (n : Nat),
      instructionOp3 (tokIx, anc) = some (AmountOp3.transfer sd d n) →
      ¬ FrozenAccount48 token (b sd) ∧ ¬ FrozenAccount48 token (b d))
    (hFb : ∀ (anc : List solana_pubkey.Pubkey) (sd : solana_pubkey.Pubkey) (n : Nat),
      instructionOp3 (tokIx, anc) = some (AmountOp3.burn sd n) → ¬ FrozenAccount48 token (b sd))
    (pack : ∀ key, transferBytes4 (b key) (c key)) :
    ∃ (writes : Writes6) (exec : Exec6),
      Raw6 writes exec (Execution21.call entryIx infos [] b w2 true
        (Body26 [] (.call tokIx infos2 signers b c true (.atom b c)) (.seq (.atom c w1) (.atom w1 w2)))) ∧
      PoolRules45 token pool (Execution21.call entryIx infos [] b w2 true
        (Body26 [] (.call tokIx infos2 signers b c true (.atom b c)) (.seq (.atom c w1) (.atom w1 w2)))) ∧
      AspisContracts.SPL_LEGACY_EXEC21.tag12Packs47 exec token ∧
      AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token := by
  have hne : entryIx ≠ tokIx := by
    intro h; apply different; rw [← hE, h, hT]
  have hne' : tokIx ≠ entryIx := fun h => hne h.symm
  let exec : Exec6 := fun ix st =>
    if ix = tokIx ∧ st = b then some c else if ix = entryIx ∧ st = b then some w2 else none
  refine ⟨fun _ _ => True, exec, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, rfl, ?_⟩
    · simp [Invoke6, exec, hne]
    · simp [Execution21.Valid, Body26, Invoke6, exec, Execution21.post, Execution21.pre]
    · simp [Body26, Execution21.post]
  · intro _
    simp only [PoolRules45, Body26, List.foldr, hE]
    exact ⟨fun h => absurd hT h, own1, own2⟩
  · intro mint pda initial init ix b' a' key hex hprog _ live _
    simp only [exec] at hex
    split_ifs at hex with h1 h2
    · injection hex with hex
      obtain ⟨hix, hb⟩ := h1
      subst hb
      subst hex
      exact ⟨live_len45 _ live, pack key⟩
    · obtain ⟨hix, _⟩ := h2
      rw [hix, hE] at hprog
      exact absurd hprog different
  · intro r before after sd d n hprog hex
    obtain ⟨ix, anc⟩ := r
    simp only [exec] at hex
    split_ifs at hex with h1 h2
    · obtain ⟨hix, hb⟩ := h1
      subst hix hb
      exact ⟨fun h => hFt anc sd d n h, fun h => hFb anc sd n h⟩
    · obtain ⟨hix, _⟩ := h2
      have : ix.program_id = token := hprog
      rw [hix, hE] at this
      exact absurd this different

theorem tx_class51_genesisOwned
    (pool token loader system nativeLoader vaultAuthority : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump pageBump vaultBump authorityBump : U8)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (g : Fin 10 → Guard14) (r : Fin 10 → Release14)
    (back : Fin 10 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (keyReturnTotality : PubkeyBytesTotality14)
    (programsDifferent : pool ≠ token) (poolNotSystem : pool ≠ system)
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (distinct : Distinct28 (Accounts28 pool token loader system nativeLoader raw))
    (tokenKey : (raw 7).key = token) (systemKey : (raw 9).key = system)
    (nonzeroKeys : NonzeroKeyDomain28 token raw)
    (separation : AspisContracts.EntryAccountSeparation.poolAccountsAt28
      (Accounts28 pool token loader system nativeLoader raw) g)
    (nonzeroBindings : ∀ bytes ∈ [deployment,registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8))
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12) :
    let a := Accounts28 pool token loader system nativeLoader raw
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize)
      (masterImage : Array U8 384#usize) (empty : EmptyRoots12)
      (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 128#usize),
    inputs.master = MasterValue12 (bytes 0) (bytes 3) (bytes 2) deployment registry authority binding (1#u32) masterBump ∧
    let laneImage := AspisRefine.PoolHash3.laneBytes3 (bytes 0) inputs.lane.lane_id laneBump
      (AspisRefine.PoolHash27.GenesisTree27 empty)
    let images := EntryImages28 token base bytes masterImage laneImage
    let cells := Cells28 a images
    let root := GenesisRoot28 pool token a cells lamports base rest (Head14 (bytes 3) (bytes 4))
      (Head14 (bytes 3) (bytes 5)) inputs.next_lane_image prefixBytes
    ObsConsistent28 pool token loader system nativeLoader vaultAuthority zero rent a bytes images g r lamports back
      inputs prefixBytes
      (SourceCopy10 token (View8 a) cells lamports base (Head14 (bytes 3) (bytes 4)))
      (VaultCopy10 token (View8 a) cells lamports base (Head14 (bytes 3) (bytes 5))) pageBump vaultBump authorityBump ∧
    (∀ i : Fin 10, cells (a i.val).data = images i) ∧
    (∀ i, solana_pubkey.Pubkey.to_bytes (KeyRoles14 token vaultAuthority zero (View8 a) i) = .ok (bytes i)) ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
     AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
     Obs28 pool token loader system nativeLoader vaultAuthority rent a (bytes 0) (bytes 1) (bytes 3) (bytes 2)
       (bytes 4) (bytes 5) pageBump vaultBump authorityBump masterImage laneImage inputs prefixBytes cells lamports
       base g r back →
     HandlerSuccess28 pool a rent runtime runtime ∧
     Antecedent29 pool token system a OneData10 rent runtime runtime cells lamports root
       (EntryInstruction28 pool a) 1#usize 1#usize ∧
     CpiFrames26 root ∧
     ∀ (fp : solana_pubkey.Pubkey) (prior : U64) (nonce : Option (solana_pubkey.Pubkey × alloc.vec.Vec U8)),
     (∀ nk d, nonce = some (nk, d) → (root.pre nk).copied_owner = system) →
     ∀ (initial : account_write.AccountCopyV1),
     TxClass51 pool token (a 6).key initial (TxOf42 root (Preimage42 root.pre fp prior nonce))
       (Rss42 token root)) := by
  have w := AspisRefine.BorrowFix29.genesis_witness29 pool token loader system nativeLoader vaultAuthority raw
    deployment registry authority binding masterBump laneBump pageBump vaultBump authorityBump base rest rent
    runtime lamports g r back fixed keyReturnTotality programsDifferent poolNotSystem systemTokenRow distinct
    tokenKey systemKey nonzeroKeys separation nonzeroBindings chunks
  dsimp only at w ⊢
  obtain ⟨zero, bytes, masterImage, empty, inputs, prefixBytes, hm, consistent, cellsEq, keysEq, final⟩ := w
  refine ⟨zero, bytes, masterImage, empty, inputs, prefixBytes, hm, consistent, cellsEq, keysEq, ?_⟩
  intro carried clone obs
  obtain ⟨handler, ant, frames⟩ := final carried clone obs
  refine ⟨handler, ant, frames, ?_⟩
  intro fp prior nonce nonceSystem initial
  obtain ⟨systemId, tokenId⟩ := ids26_42 ant.1
  let x := Tx49.genesisProgramOwned system _ _ _ _ _ _ _ _ _ _ _
    ⟨AspisRefine.BorrowFix49.weak_of_full26 .genesis pool token system _ _ _ _ _ _ _ _ _ _ _ ant.1, ant.2⟩ frames
    (txFacts42 pool token system _ _ (systemTokenRow system token systemId tokenId)
      (preprocess42 system systemId _ fp prior nonce nonceSystem)
      (poolCalls_genesisRoot42 pool token _ _ _ _ _ _ _ _ _ programsDifferent))
  let a := Accounts28 pool token loader system nativeLoader raw
  let laneImage := AspisRefine.PoolHash3.laneBytes3 (bytes 0) inputs.lane.lane_id laneBump
    (AspisRefine.PoolHash27.GenesisTree27 empty)
  let images := EntryImages28 token base bytes masterImage laneImage
  let cells := Cells28 a images
  have k46 : (View8 a 4).key ≠ (View8 a 6).key := fun h =>
    absurd (distinct 4 6 (by decide) (by decide) h) (by decide)
  have e4 := entry_world_at28 a distinct cells lamports rest 4 (by decide)
  have e6 := entry_world_at28 a distinct cells lamports rest 6 (by decide)
  have c4 := cellsEq ⟨4, by decide⟩
  have c6 := cellsEq ⟨6, by decide⟩
  simp only [EntryImages28] at c4 c6
  obtain ⟨writes, exec, trace, rules, spl, rowF⟩ := owned_shape51 pool token programsDifferent
    (EntryInstruction28 pool a) (Plan14 token (View8 a)).instruction rfl rfl
    (Entry26 (layout26 .genesis) a) (Settle26 (layout26 .genesis) a) [(a 5).key]
    (EntryWorld28 a cells lamports rest)
    (CpiAfter28 token a cells lamports base rest (Head14 (bytes 3) (bytes 4)) (Head14 (bytes 3) (bytes 5)))
    (LaneAfter28 token a cells lamports base rest (Head14 (bytes 3) (bytes 4)) (Head14 (bytes 3) (bytes 5))
      inputs.next_lane_image)
    (PageAfter28 token a cells lamports base rest (Head14 (bytes 3) (bytes 4)) (Head14 (bytes 3) (bytes 5))
      inputs.next_lane_image prefixBytes)
    (splice_owner_row45 pool _ _ _ _ _) (splice_owner_row45 pool _ _ _ _ _)
    (fun anc sd d n h => by
      rw [show (Plan14 token (View8 a)).instruction = transferOne2 token (View8 a 4).key (View8 a 3).key (View8 a 6).key (View8 a 5).key from rfl, decode_in45] at h
      injection h with h
      injection h with h1 h2 h3
      subst h1 h2
      exact ⟨entry_notFrozen51 token _ cells lamports base _ 1#u8 _ _ e4 c4,
        entry_notFrozen51 token _ cells lamports base _ 0#u8 _ _ e6 c6⟩)
    (fun anc sd n h => by
      rw [show (Plan14 token (View8 a)).instruction = transferOne2 token (View8 a 4).key (View8 a 3).key (View8 a 6).key (View8 a 5).key from rfl, decode_in45] at h
      cases h)
    (fun key => copies_pack46 token (View8 a) cells lamports base (EntryWorld28 a cells lamports rest)
      (Head14 (bytes 3) (bytes 4)) (Head14 (bytes 3) (bytes 5)) k46 e4 e6 c4 c6 key)
  exact TxClass51.kind x rfl writes exec rowF trace rules spl


#print axioms entry_notFrozen51
#print axioms owned_shape51
#print axioms tx_class51_genesisOwned
end AspisRefine.BorrowFix51
end
