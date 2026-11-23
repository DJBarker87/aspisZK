import AspisOwnedShape46

/-! Round 46, part 3b. Kind 1 (FreshGenesis, program-owned page): the kind class `TxClass45.kind` is
inhabited by the round 42 transaction, with `trace` (`Raw6` at the genesis root), `rules` (`PoolRules45`: the
lane and page-prefix atoms are `Splice10` writes that keep every owner) and `spl` (`transferPacks45`, from
`copies_pack46`). The hypotheses are those of `tx_witness42_genesisOwned`, unchanged; the conclusion replaces
the `Tx41` inhabitant and the solvency inequality by membership of `TxClass45` for every `initial`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix46
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17 AspisRefine.BorrowFix29
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix42 AspisRefine.BorrowFix44 AspisRefine.BorrowFix45
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.BorrowFix28
attribute [local instance] Classical.propDecidable

theorem tx_class46_genesisOwned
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
     TxClass45 pool token (a 6).key initial (TxOf42 root (Preimage42 root.pre fp prior nonce))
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
  let x := Tx41.genesisProgramOwned system _ _ _ _ _ _ _ _ _ _ _ ant frames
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
  obtain ⟨writes, exec, trace, rules, spl⟩ := owned_shape46 pool token programsDifferent
    (EntryInstruction28 pool a) (Plan14 token (View8 a)).instruction rfl rfl
    (Entry26 (layout26 .genesis) a) (Settle26 (layout26 .genesis) a) [(a 5).key]
    (EntryWorld28 a cells lamports rest)
    (CpiAfter28 token a cells lamports base rest (Head14 (bytes 3) (bytes 4)) (Head14 (bytes 3) (bytes 5)))
    (LaneAfter28 token a cells lamports base rest (Head14 (bytes 3) (bytes 4)) (Head14 (bytes 3) (bytes 5))
      inputs.next_lane_image)
    (PageAfter28 token a cells lamports base rest (Head14 (bytes 3) (bytes 4)) (Head14 (bytes 3) (bytes 5))
      inputs.next_lane_image prefixBytes)
    (splice_owner_row45 pool _ _ _ _ _) (splice_owner_row45 pool _ _ _ _ _)
    (fun key => copies_pack46 token (View8 a) cells lamports base (EntryWorld28 a cells lamports rest)
      (Head14 (bytes 3) (bytes 4)) (Head14 (bytes 3) (bytes 5)) k46 e4 e6 c4 c6 key)
  exact TxClass45.kind x rfl writes exec trace rules spl

#print axioms tx_class46_genesisOwned
end AspisRefine.BorrowFix46
end
