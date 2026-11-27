import AspisTxFresh42
import AspisRolloverCreate40

/-! Round 42, kind 4. A transaction-level inhabitant of `Tx41` for the FreshRollover deposit with a
System-created page, on the create_account branch (the transfer+allocate+assign and allocate+assign
branches are the round 40 witnesses `rollover_system_witness40rt` and `40ra`). Hypotheses: those of
`rollover_system_witness40rc`, unchanged, and no other. The System-call instruction `ix` addresses the
System program by `builderRow`, and the System program is not the Pool by `poolNotSystem`, so the
tree holds one Pool call. Row S (`SystemBodies26 system root`) is the witness's own conclusion and
enters `Tx41.genesisSystemCreated` as `rowS`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix42
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix2 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17
open AspisRefine.BorrowFix30 AspisRefine.BorrowFix31 AspisRefine.PoolHash3 AspisRefine.PoolHash30
open AspisRefine.PoolHash2 AspisRefine.Pool AspisRefine.Payment AspisRefine.BorrowFix40R
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected
open AspisRefine.BorrowFix16 AspisRefine.BorrowFix41 AspisRefine.BorrowFix40R
attribute [local instance] Classical.propDecidable

/-- The System-created rollover root contains exactly one Pool call, given that the System call
is not addressed to the Pool. -/
theorem poolCalls_rolloverSysRoot42 (c : Ctx30) (different : c.pool ≠ c.token)
    (sysNotPool : c.ix.program_id ≠ c.pool) :
    AspisRefine.BorrowFix11.PoolCalls11 c.pool (RolloverRoot30 c) = 1 := by
  have h2 : c.token ≠ c.pool := fun h => different h.symm
  have hp : (Plan14 c.token c.V).instruction.program_id = c.token := rfl
  simp [RolloverRoot30, Body26, sysCall30, tokenCall30, AspisRefine.BorrowFix11.PoolCalls11,
    EntryInstruction30, hp, h2, sysNotPool]

theorem tx_witness42_rolloverSystem
    (pool token loader system nativeLoader vaultAuthority : solana_pubkey.Pubkey)
    (raw : Nat → solana_account_info.AccountInfo)
    (deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump pageBump0 pageBump vaultBump authorityBump : U8)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (rent rentS : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (m lam : U64) (ix : solana_instruction.Instruction)
    (g : Fin 11 → Guard14) (r : Fin 11 → Release14)
    (back : Fin 11 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (keyReturnTotality : PubkeyBytesTotality14)
    (programsDifferent : pool ≠ token) (poolNotSystem : pool ≠ system)
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (builderRow : AspisContracts.SdkInstructionBuilders.poolCreateAccount)
    (boundRow : AspisContracts.SdkInstructionBuilders.systemMetas33)
    (existRow : AspisContracts.SdkInstructionBuilders.systemMetasExist33)
    (distinct : Distinct30 (Accounts30 pool token loader system nativeLoader raw))
    (tokenKey : (raw 8).key = token) (systemKey : (raw 10).key = system)
    (nonzeroKeys : NonzeroKeyDomain30 token (Accounts30 pool token loader system nativeLoader raw))
    (separation : AspisContracts.EntryAccountSeparation.poolAccountsAt30
      (Accounts30 pool token loader system nativeLoader raw) g)
    (nonzeroBindings : ∀ bytes ∈ [deployment,registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8))
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (zeroLamports : lamports (Accounts30 pool token loader system nativeLoader raw 3).lamports = 0#u64)
    (builderEq : solana_system_interface.instruction.create_account (raw 9).key (raw 3).key
      (core.cmp.impls.OrdU64.max m 1#u64) 8256#u64 pool = .ok ix) :
    let a := Accounts30 pool token loader system nativeLoader raw
    let V := V30 pool token loader raw
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize)
      (masterImage : Array U8 384#usize) (empty : EmptyRoots12)
      (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 96#usize),
    let laneImage := AspisRefine.PoolHash3.laneBytes3 (bytes 0) inputs.lane.lane_id laneBump inputs.lane.tree
    let pageImage := CurrentPage30 (bytes 1) ZeroDigest11 inputs.lane.tree.root
    let images := EntryImages30 token base bytes masterImage laneImage pageImage
    let cells := Cells30 a images
    let c : Ctx30 := ⟨pool,token,a,V,cells,lamports,base,rest,lam,core.cmp.impls.OrdU64.max m 1#u64,
      Head14 (bytes 3) (bytes 4),Head14 (bytes 3) (bytes 5),inputs.next_lane_image,prefixBytes,ix⟩
    let root := RolloverRoot30 c
    ObsConsistent30 pool token loader system nativeLoader vaultAuthority zero rent rentS a V bytes images g r lamports
      back inputs prefixBytes
      (SourceCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 4)))
      (VaultCopy10 token V cells lamports base (Head14 (bytes 3) (bytes 5))) pageBump0 vaultBump authorityBump
      pageBump m (core.cmp.impls.OrdU64.max m 1#u64) lam ix (CreatedPage30 pool lam)
      (SeedsBump30 (bytes 1) 1#u64 pageBump) ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
     AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
     Obs30 pool token loader system nativeLoader vaultAuthority rent rentS a V (bytes 0) (bytes 1) (bytes 3) (bytes 2)
       (bytes 4) (bytes 5) pageBump0 pageBump vaultBump authorityBump masterImage laneImage inputs prefixBytes
       cells lamports base g r back m lam ix →
     HandlerSuccess30 pool a rent runtime runtime ∧
     Antecedent40 pool token system a OneData10 rent runtime runtime cells lamports root
       (EntryInstruction30 pool a) 1#usize 1#usize ∧
     CpiFrames26 root ∧ SystemBodies26 system root ∧
     ∀ (fp : solana_pubkey.Pubkey) (prior : U64) (nonce : Option (solana_pubkey.Pubkey × alloc.vec.Vec U8)),
     (∀ nk d, nonce = some (nk, d) → (root.pre nk).copied_owner = system) →
     ∃ x : Tx41 pool token (TxOf42 root (Preimage42 root.pre fp prior nonce)) (Rss42 token root),
       x.kind42 = 4 ∧ x.vault = (a 7).key ∧
       PhysicalTransaction pool token (a 7).key (TxOf42 root (Preimage42 root.pre fp prior nonce))
         (Rss42 token root) ∧
       SolvencyConclusion4 pool token (a 7).key [Rss42 token root]
         (TxOf42 root (Preimage42 root.pre fp prior nonce)).1.before
         (TxOf42 root (Preimage42 root.pre fp prior nonce)).1.after)   := by
  have w := AspisRefine.BorrowFix40R.rollover_system_witness40rc pool token loader system nativeLoader vaultAuthority
    raw deployment registry authority binding masterBump laneBump pageBump0 pageBump vaultBump authorityBump base rest rent
    rentS runtime lamports m lam ix g r back fixed keyReturnTotality programsDifferent poolNotSystem
    systemTokenRow builderRow boundRow existRow distinct tokenKey systemKey nonzeroKeys separation
    nonzeroBindings chunks zeroLamports builderEq
  dsimp only at w ⊢
  obtain ⟨zero, bytes, masterImage, empty, inputs, prefixBytes, consistent, final⟩ := w
  refine ⟨zero, bytes, masterImage, empty, inputs, prefixBytes, consistent, ?_⟩
  intro carried clone obs
  obtain ⟨handler, ant, frames, rowS⟩ := final carried clone obs
  refine ⟨handler, ant, frames, rowS, ?_⟩
  intro fp prior nonce nonceSystem
  obtain ⟨systemId, tokenId⟩ := ids26_42 ant.1
  have sysNotPool : ix.program_id ≠ pool := by
    obtain ⟨s, sid, hs⟩ := builderRow _ _ _ _ _ ix builderEq
    have : s = system := by
      have := sid.symm.trans systemId
      exact (Result.ok_injective this)
    subst this
    rw [hs]
    exact fun h => poolNotSystem h.symm
  let x := Tx41.rolloverSystemCreated system _ _ _ _ _ _ _ _ _ _ _ ⟨systemTokenRow, boundRow⟩ ant frames rowS
    (txFacts42 pool token system _ _ (systemTokenRow system token systemId tokenId)
      (preprocess42 system systemId _ fp prior nonce nonceSystem)
      (poolCalls_rolloverSysRoot42 _ programsDifferent sysNotPool))
  exact ⟨x, rfl, rfl, (layer2_all_kinds41 x).1, (layer2_all_kinds41 x).2⟩

#print axioms poolCalls_rolloverSysRoot42
#print axioms tx_witness42_rolloverSystem
end AspisRefine.BorrowFix42
end
