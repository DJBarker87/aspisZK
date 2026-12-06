import AspisTxFresh42
import AspisRolloverOwnedWhole34

/-! Round 42, kind 2. A transaction-level inhabitant of `Tx41` for the FreshRollover deposit with a
program-owned next page. Hypotheses: those of `rollover_owned_witness34`, unchanged, and no other.
The System and Token identities are read from `Antecedent34`, and the System/Token distinctness is
the adopted row `poolSystemTokenDistinct`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix42
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix30 AspisRefine.BorrowFix34
open AspisRefine.PoolHash3 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix41
attribute [local instance] Classical.propDecidable

/-- The program-owned rollover root contains exactly one Pool call. -/
theorem poolCalls_ownedRoot42 (c : Ctx30) (different : c.pool ≠ c.token) :
    AspisRefine.BorrowFix11.PoolCalls11 c.pool (OwnedRoot34 c) = 1 := by
  have h2 : c.token ≠ c.pool := fun h => different h.symm
  have hp : (Plan14 c.token c.V).instruction.program_id = c.token := rfl
  simp [OwnedRoot34, Body26, tokenCall34, AspisRefine.BorrowFix11.PoolCalls11, EntryInstruction30, hp, h2]

theorem tx_witness42_rolloverOwned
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
     ∃ x : Tx41 pool token (TxOf42 root (Preimage42 root.pre fp prior nonce)) (Rss42 token root),
       x.kind42 = 2 ∧ x.vault = (a 7).key ∧
       PhysicalTransaction pool token (a 7).key (TxOf42 root (Preimage42 root.pre fp prior nonce))
         (Rss42 token root) ∧
       SolvencyConclusion4 pool token (a 7).key [Rss42 token root]
         (TxOf42 root (Preimage42 root.pre fp prior nonce)).1.before
         (TxOf42 root (Preimage42 root.pre fp prior nonce)).1.after)   := by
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
  intro fp prior nonce nonceSystem
  obtain ⟨systemId, tokenId⟩ := ids26_42 ant.1
  let x := Tx41.rolloverProgramOwned system _ _ _ _ _ _ _ _ _ _ _ ant frames
    (txFacts42 pool token system _ _ (systemTokenRow system token systemId tokenId)
      (preprocess42 system systemId _ fp prior nonce nonceSystem)
      (poolCalls_ownedRoot42 _ programsDifferent))
  exact ⟨x, rfl, rfl, (layer2_all_kinds41 x).1, (layer2_all_kinds41 x).2⟩

#print axioms poolCalls_ownedRoot42
#print axioms tx_witness42_rolloverOwned
end AspisRefine.BorrowFix42
end
