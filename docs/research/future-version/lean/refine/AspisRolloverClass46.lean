import AspisOwnedShape46

/-! Round 46, part 3c. Kind 2 (FreshRollover, program-owned next page): `TxClass45.kind` is inhabited by the
round 42 transaction. Same shape as kind 1 (the Token call, the lane write, the page-prefix write); the Token
accounts are the eight-account view `V30` of the eleven supplied accounts (view positions 4 and 6 are the
accounts 5 and 7). The hypotheses are those of `tx_witness42_rolloverOwned`, unchanged. -/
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
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix30 AspisRefine.BorrowFix34
open AspisRefine.PoolHash3 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix42 AspisRefine.BorrowFix44 AspisRefine.BorrowFix45
open AspisRefine.Pool.VaultCons.Trace6
attribute [local instance] Classical.propDecidable

theorem rollover_views46 (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo) (cells : PoolCellBytes) (lamports : PoolCellLamports) :
    (V30 pool token loader raw 4).key = (Accounts34 pool token loader system nativeLoader raw 5).key ∧
    InfoCopy10 cells lamports (V30 pool token loader raw 4) =
      InfoCopy10 cells lamports (Accounts34 pool token loader system nativeLoader raw 5) ∧
    (V30 pool token loader raw 4).data = (Accounts34 pool token loader system nativeLoader raw 5).data ∧
    (V30 pool token loader raw 6).key = (Accounts34 pool token loader system nativeLoader raw 7).key ∧
    InfoCopy10 cells lamports (V30 pool token loader raw 6) =
      InfoCopy10 cells lamports (Accounts34 pool token loader system nativeLoader raw 7) ∧
    (V30 pool token loader raw 6).data = (Accounts34 pool token loader system nativeLoader raw 7).data := by
  simp [V30, Accounts13, Raw8R, Map8_30, Accounts34, InfoCopy10]

theorem tx_class46_rolloverOwned
    (pool token loader system nativeLoader vaultAuthority : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump pageBump0 pageBump vaultBump authorityBump : U8)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports)
    (g : Fin 11 → Guard14) (r : Fin 11 → Release14)
    (back : Fin 11 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (keyReturnTotality : PubkeyBytesTotality14)
    (programsDifferent : pool ≠ token)
    (distinct : Distinct30 (Accounts34 pool token loader system nativeLoader raw))
    (tokenKey : (raw 8).key = token) (systemKey : (raw 10).key = system)
    (nonzeroKeys : NonzeroKeyDomain30 token (Accounts34 pool token loader system nativeLoader raw))
    (separation : AspisContracts.EntryAccountSeparation.poolAccountsAt30
      (Accounts34 pool token loader system nativeLoader raw) g)
    (nonzeroBindings : ∀ bytes ∈ [deployment,registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8))
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct) :
    let a := Accounts34 pool token loader system nativeLoader raw
    let V := V30 pool token loader raw
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize)
      (masterImage : Array U8 384#usize) (empty : EmptyRoots12)
      (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 96#usize),
    inputs.master = MasterValue12 (bytes 0) (bytes 3) (bytes 2) deployment registry authority binding (1#u32) masterBump ∧
    inputs.lane.tree.next_leaf_index = 255#u64 ∧
    let laneImage := AspisRefine.PoolHash3.laneBytes3 (bytes 0) inputs.lane.lane_id laneBump inputs.lane.tree
    let pageImage := CurrentPage30 (bytes 1) ZeroDigest11 inputs.lane.tree.root
    let images := EntryImages34 token base bytes masterImage laneImage pageImage
    let cells := Cells30 a images
    let c : Ctx30 := ⟨pool,token,a,V,cells,lamports,base,rest,0#u64,0#u64,
      Head14 (bytes 3) (bytes 4),Head14 (bytes 3) (bytes 5),inputs.next_lane_image,prefixBytes,
      EntryInstruction30 pool a⟩
    let root := OwnedRoot34 c
    ObsConsistent34 pool token loader system nativeLoader vaultAuthority zero rent a V bytes images g r lamports
      back inputs prefixBytes
      (SourceCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 4)))
      (VaultCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 5))) pageBump0 vaultBump authorityBump
      pageBump ∧
    (∀ i : Fin 11, cells (a i.val).data = images i) ∧
    (∀ i, solana_pubkey.Pubkey.to_bytes (KeyRoles14 token vaultAuthority zero V i) = .ok (bytes i)) ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
     AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
     Obs34 pool token loader system nativeLoader vaultAuthority rent a V (bytes 0) (bytes 1) (bytes 3) (bytes 2)
       (bytes 4) (bytes 5) pageBump0 pageBump vaultBump authorityBump masterImage laneImage inputs prefixBytes
       cells lamports base g r back →
     HandlerSuccess34 pool a rent runtime runtime ∧
     Antecedent34 pool token system a OneData10 rent runtime runtime cells lamports root
       (EntryInstruction30 pool a) 1#usize 1#usize ∧
     CpiFrames26 root ∧
     ∀ (fp : solana_pubkey.Pubkey) (prior : U64) (nonce : Option (solana_pubkey.Pubkey × alloc.vec.Vec U8)),
     (∀ nk d, nonce = some (nk, d) → (root.pre nk).copied_owner = system) →
     ∀ (initial : account_write.AccountCopyV1),
     TxClass45 pool token (a 7).key initial (TxOf42 root (Preimage42 root.pre fp prior nonce))
       (Rss42 token root)) := by
  have w := AspisRefine.BorrowFix34.rollover_owned_witness34 pool token loader system nativeLoader vaultAuthority raw
    deployment registry authority binding masterBump laneBump pageBump0 pageBump vaultBump authorityBump base rest
    rent runtime lamports g r back fixed keyReturnTotality programsDifferent distinct tokenKey systemKey
    nonzeroKeys separation nonzeroBindings chunks
  dsimp only at w ⊢
  obtain ⟨zero, bytes, masterImage, empty, inputs, prefixBytes, hm, hl, consistent, cellsEq, keysEq, final⟩ := w
  refine ⟨zero, bytes, masterImage, empty, inputs, prefixBytes, hm, hl, consistent, cellsEq, keysEq, ?_⟩
  intro carried clone obs
  obtain ⟨handler, ant, frames⟩ := final carried clone obs
  refine ⟨handler, ant, frames, ?_⟩
  intro fp prior nonce nonceSystem initial
  let a := Accounts34 pool token loader system nativeLoader raw
  let V := V30 pool token loader raw
  let laneImage := AspisRefine.PoolHash3.laneBytes3 (bytes 0) inputs.lane.lane_id laneBump inputs.lane.tree
  let pageImage := CurrentPage30 (bytes 1) ZeroDigest11 inputs.lane.tree.root
  let images := EntryImages34 token base bytes masterImage laneImage pageImage
  let cells := Cells30 a images
  let c : Ctx30 := ⟨pool,token,a,V,cells,lamports,base,rest,0#u64,0#u64,
    Head14 (bytes 3) (bytes 4),Head14 (bytes 3) (bytes 5),inputs.next_lane_image,prefixBytes,
    EntryInstruction30 pool a⟩
  obtain ⟨systemId, tokenId⟩ := ids26_42 ant.1
  let x := Tx41.rolloverProgramOwned system _ _ _ _ _ _ _ _ _ _ _ ant frames
    (txFacts42 pool token system _ _ (systemTokenRow system token systemId tokenId)
      (preprocess42 system systemId _ fp prior nonce nonceSystem)
      (poolCalls_ownedRoot42 _ programsDifferent))
  obtain ⟨vk4, vi4, vd4, vk6, vi6, vd6⟩ := rollover_views46 pool token loader system nativeLoader raw cells lamports
  have k46 : (V30 pool token loader raw 4).key ≠ (V30 pool token loader raw 6).key := by
    rw [vk4, vk6]
    exact fun h => absurd (distinct 5 7 (by decide) (by decide) h) (by decide)
  have e4 : EntryWorld30 a cells lamports rest (V30 pool token loader raw 4).key =
      InfoCopy10 cells lamports (V30 pool token loader raw 4) := by
    rw [vk4, vi4]; exact entry_world_at30 a distinct cells lamports rest 5 (by decide)
  have e6 : EntryWorld30 a cells lamports rest (V30 pool token loader raw 6).key =
      InfoCopy10 cells lamports (V30 pool token loader raw 6) := by
    rw [vk6, vi6]; exact entry_world_at30 a distinct cells lamports rest 7 (by decide)
  have c4 : cells (V30 pool token loader raw 4).data =
      (TokenImage10 base token (Head14 (bytes 3) (bytes 4)) 1#u8).copied_data.deref := by
    rw [vd4]; have := cellsEq ⟨5, by decide⟩
    simpa [EntryImages34, EntryImages30] using this
  have c6 : cells (V30 pool token loader raw 6).data =
      (TokenImage10 base token (Head14 (bytes 3) (bytes 5)) 0#u8).copied_data.deref := by
    rw [vd6]; have := cellsEq ⟨7, by decide⟩
    simpa [EntryImages34, EntryImages30] using this
  obtain ⟨writes, exec, trace, rules, spl⟩ := owned_shape46 pool token programsDifferent
    (EntryInstruction30 pool a) (Plan14 token V).instruction rfl rfl
    (Entry26 (layout26 .rollover) a) (Settle26 (layout26 .rollover) a) [(a 6).key]
    (b30 c) (c34 c) (w1_34 c) (w2_34 c)
    (splice_owner_row45 pool _ _ _ _ _) (splice_owner_row45 pool _ _ _ _ _)
    (fun key => copies_pack46 token V cells lamports base (b30 c)
      (Head14 (bytes 3) (bytes 4)) (Head14 (bytes 3) (bytes 5)) k46 e4 e6 c4 c6 key)
  exact TxClass45.kind x rfl writes exec trace rules spl

#print axioms rollover_views46
#print axioms tx_class46_rolloverOwned
end AspisRefine.BorrowFix46
end
