import AspisGenesisFrames29

/-! Round 29. `Statement29`: the whole conclusion of `Statement26 .genesis`,
unchanged, for the program-owned page preparation, from the same antecedent.
Before/after relative to `Statement26 .genesis`:
 * the antecedent `Antecedent26 .genesis` is kept entire and one conjunct is
   added, `PageProgramOwned29` (the page's entry owner is the pool), which
   selects the right disjunct of `PageFresh26` when `pool ≠ system` and fixes
   the preparation as `ProgramOwnedZeroed`;
 * the hypothesis `SystemBodies26 system root` (candidate row S) is not taken:
   no System call occurs in this mode, so it is not used;
 * `CpiFrames26 root` is kept (the adopted METAS-form clause at the Token call);
 * the conclusion is verbatim, with the preparation instantiated to the zeroed
   one in the existential. -/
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
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Layer 1 target for ONE genesis deposit with the program-owned zeroed page. -/
def Statement29 : Prop :=
  ∀ (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize),
  Antecedent29 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top →
  CpiFrames26 root →
  let L := layout26 .genesis
  LocalPhysical10 pool token (a (L.token + 3)).key root ∧ depth = 1#usize ∧
  ∃ (inputs : pair_forest.DepositInputsV1) (prep : processor.FreshPdaPreparationV1) (bump : U8)
      (plan : vault.LegacyDepositTransferPlanV1) (prefixBytes : Slice U8),
    SourceSites26 pool .genesis a data inputs prep bump plan prefixBytes ∧
    plan.instruction.program_id = token ∧
    plan.source = (a (L.token + 1)).key ∧ plan.mint = (a L.token).key ∧
    plan.vault = (a (L.token + 3)).key ∧ plan.authority = (a (L.token + 2)).key ∧
    (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = inputs.amount.val * unit.val) ∧
    TransferChecked10 token (a (L.token + 1)).key (a L.token).key (a (L.token + 3)).key
      (a (L.token + 2)).key plan.amount plan.decimals = .ok plan.instruction ∧
    scopedReceipts16 token [] root = [(plan.instruction,[pool])] ∧
    ∃ bump', vault.pool_v1_vault_token_account_address pool (a 0).key =
      .ok ((a (L.token + 3)).key,bump')

variable {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize}

/-- The receipt at any source tuple of this execution (the tuple is unique). -/
theorem receipts_at29
    (h : Antecedent29 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top)
    (inputs : pair_forest.DepositInputsV1) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
    (prefixBytes : Slice U8)
    (source : SourceSites26 pool .genesis a data inputs .ProgramOwnedZeroed bump plan prefixBytes) :
    scopedReceipts16 token [] root = [(plan.instruction,[pool])] := by
  obtain ⟨inputs',bump',plan',prefixBytes',source',receipts⟩ := receipts29 h
  obtain ⟨hi,-,-,hp,-⟩ := source_sites_unique28 pool a data inputs inputs' _ _ bump bump' plan plan' _ _ source source'
  subst hi hp
  exact receipts

/-- With `pool ≠ system` the program-owned restriction is the zeroed-page
disjunct of `PageFresh26`: the page really is 8256 zero bytes. -/
theorem zeroed_page29 (different : pool ≠ system)
    (h : Antecedent29 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    (root.pre (a 2).key).copied_data.deref.val.length = 8256 ∧
      ∀ x ∈ (root.pre (a 2).key).copied_data.deref.val, x = 0#u8 := by
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,programs,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨-,-,fresh⟩ := modeEntry
  rcases fresh with ⟨owner,-⟩ | ⟨-,length,zero⟩
  · exact absurd (pageOwned.symm.trans owner) different
  · exact ⟨length,zero⟩

/-- The program-owned restriction follows from the page info's owner field and
the adopted entry-owner row. -/
theorem page_owned_of29
    (h : Antecedent26 .genesis pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top)
    (owner : (a 2).owner = pool) : PageProgramOwned29 pool a root := by
  rcases h with ⟨fixed,dataEq,programs,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have := entryOwner _ _ (entry_index29 a 2 (by decide))
  unfold PageProgramOwned29
  rw [this]
  exact owner

/-- Every clause of the conclusion of `Statement26 .genesis`, from the same
antecedent, for the program-owned page preparation. -/
theorem deposit_layer1_29 : Statement29 := by
  intro pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top h frame
  obtain ⟨inputs,bump,plan,prefixBytes,source,program,src,mint,dst,auth,amount,wire,pda⟩ := shared29 h
  exact ⟨⟨rootSuccess29 h,endpoints29 h,frames29 h frame,nested29 h,tokenEffects29 h,scope29 h⟩,depth29 h,
    inputs,.ProgramOwnedZeroed,bump,plan,prefixBytes,source,program,src,mint,dst,auth,amount,wire,
    receipts_at29 h inputs bump plan prefixBytes source,pda⟩

#print axioms receipts_at29
#print axioms zeroed_page29
#print axioms page_owned_of29
#print axioms deposit_layer1_29
end AspisRefine.BorrowFix29
end
