import AspisGenesisStatement29
import AspisGenesisWhole28
import AspisDepositLayer2Plug26

/-! Round 29. (1) The relative joint witness of round 28, re-read for the
program-owned restriction: the same ten-account tuple satisfies `Antecedent29`
(the page's entry owner is the pool) and `CpiFrames26`, so the hypotheses of
`Statement29` are satisfiable relative to the round 28 rows and observations.
(2) The Layer 2 consumer of `Statement29`: here the Layer 1 statement is the
PROVED theorem `deposit_layer1_29`, not a hypothesis. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix29
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17
open AspisRefine.BorrowFix26Plug AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix7Proof
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.BorrowFix16Plug
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Layer 2 for one genesis deposit with the program-owned page, from the
proved Layer 1 theorem. -/
theorem deposit_layer2_plug29 :
    ∀ (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize),
    Antecedent29 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top →
    CpiFrames26 root →
    ∀ (t : ObservedTransaction13) (rss : List (List Receipt1)), system ≠ token →
    AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1 → t.1.committed = true →
    t.1.instructions = t.2.map Prod.fst → t.2.map Prod.fst = [root] →
    Thread21 t.1.instructions t.1.entry t.1.tentative →
    rss = t.2.map (fun r => scopedReceipts16 token [] r.1) → PoolCalls11 pool root = 1 →
    PhysicalTransaction pool token (a 6).key t rss ∧
    SolvencyConclusion4 pool token (a 6).key [rss] t.1.before t.1.after := by
  intro pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top h frame
    t rss systemDifferent preprocess committed rootEnumeration soleRoot threading receiptAssembly onlyPool
  have result := deposit_layer1_29 pool token system a data rent runtime runtimeOut cells lamports root
    entryIx depth top h frame
  obtain ⟨h26,-⟩ := h
  obtain ⟨-,-,-,-,-,-,nonnative,-,-,-,-,-,-,-,-,-,-,-,-,-,allSuccess,-⟩ := h26
  exact layer2_of_local26 pool token _ system root nonnative allSuccess result.1 t rss systemDifferent
    preprocess committed rootEnumeration soleRoot threading receiptAssembly

/-- The round 28 witness satisfies the added conjunct and the frame clause. -/
theorem genesis_witness29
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
     CpiFrames26 root) 
:= by
  have w := genesis_whole_and_consistent28 pool token loader system nativeLoader vaultAuthority raw deployment registry authority binding masterBump laneBump pageBump vaultBump authorityBump base rest rent runtime lamports g r back fixed keyReturnTotality programsDifferent poolNotSystem systemTokenRow distinct tokenKey systemKey nonzeroKeys separation nonzeroBindings chunks
  dsimp only at w ⊢
  obtain ⟨zero,bytes,masterImage,empty,inputs,prefixBytes,hm,consistent,cellsEq,keysEq,final⟩ := w
  refine ⟨zero,bytes,masterImage,empty,inputs,prefixBytes,hm,consistent,cellsEq,keysEq,?_⟩
  intro carried clone obs
  obtain ⟨handler,ant,frames,-⟩ := final carried clone obs
  exact ⟨handler,⟨ant,page_owned_of29 ant (by simp [Accounts28])⟩,frames⟩

#print axioms deposit_layer2_plug29
#print axioms genesis_witness29
end AspisRefine.BorrowFix29
end
