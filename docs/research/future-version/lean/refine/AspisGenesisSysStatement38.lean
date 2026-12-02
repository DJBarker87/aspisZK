import AspisGenesisSysLink38
import AspisDepositLayer2Plug26

/-! Round 38. `deposit_layer1_38` and `deposit_layer2_plug38`: the Layer 1 theorem for
ONE genesis deposit with a System-created page (the `CreateOrAllocateSystemOwned`
preparation), relative to candidate row S (`SystemBodies26`, with the owner), the
builder projection `systemMetas33` (a projection of the adopted
`SdkInstructionBuilders` row), the adopted `poolSystemTokenDistinct`, and the
antecedent `Antecedent38`, which is `Antecedent26 .genesis` with `pool ≠ system`, the
System-owned page, `HelperLink38` (identification 4(c)) and the occurrence-argument
copy row `LastSystemCopyRow38`. The conclusion is the conclusion of
`Statement26 .genesis` with the preparation instantiated. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix38
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17 AspisRefine.BorrowFix29
open AspisRefine.BorrowFix30 AspisRefine.BorrowFix31
open AspisRefine.BorrowFix26Plug AspisRefine.BorrowFix7Proof
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.BorrowFix16Plug
attribute [local instance] Classical.propDecidable

/-- Layer 1 target for ONE genesis deposit with the System-created page. -/
def Statement38 : Prop :=
  ∀ (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize),
  AspisContracts.SdkConstant.poolSystemTokenDistinct →
  AspisContracts.SdkInstructionBuilders.systemMetas33 →
  Antecedent38 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top →
  CpiFrames26 root →
  SystemBodies26 system root →
  let L := layout26 .genesis
  LocalPhysical10 pool token (a (L.token + 3)).key root ∧ depth = 1#usize ∧
  ∃ (inputs : pair_forest.DepositInputsV1) (prep : processor.FreshPdaPreparationV1) (bump : U8)
      (plan : vault.LegacyDepositTransferPlanV1) (prefixBytes : Slice U8),
    SourceSites26 pool .genesis a data inputs prep bump plan prefixBytes ∧
    plan.instruction.program_id = token ∧
    plan.source = (a (L.token + 1)).key ∧ plan.mint = (a L.token).key ∧
    plan.vault = (a (L.token + 3)).key ∧ plan.authority = (a (L.token + 2)).key ∧
    (∃ unit : U64,
        vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧
        plan.amount.val = inputs.amount.val * unit.val) ∧
    TransferChecked10 token (a (L.token + 1)).key (a L.token).key (a (L.token + 3)).key
      (a (L.token + 2)).key plan.amount plan.decimals = .ok plan.instruction ∧
    scopedReceipts16 token [] root = [(plan.instruction,[pool])] ∧
    ∃ bump', vault.pool_v1_vault_token_account_address pool (a 0).key =
      .ok ((a (L.token + 3)).key,bump')

/-- Every clause of the conclusion of `Statement26 .genesis`, from the same antecedent,
for the System-created page. -/
theorem deposit_layer1_38 : Statement38 := by
  intro pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top systemTokenRow row h
    frame rowS
  have hB := antecedentB38_of38 row h
  obtain ⟨inputs,bump,plan,prefixBytes,source,program,src,mint,dst,auth,amount,wire,pda⟩ := shared38 hB
  obtain ⟨inputs',bump',plan',prefixBytes',source',receipts⟩ := receipts38 systemTokenRow rowS hB
  obtain ⟨hi,-,-,hp,-⟩ := source_sites_unique28 pool a data inputs inputs' _ _ bump bump' plan plan' _ _ source source'
  subst hi hp
  exact ⟨⟨rootSuccess38 systemTokenRow rowS hB,endpoints38 systemTokenRow rowS hB,
    frames38 systemTokenRow rowS hB frame,nested38 systemTokenRow rowS hB,
    tokenEffects38 systemTokenRow rowS hB,scope38 systemTokenRow rowS hB⟩,depth38 hB,
    inputs,.CreateOrAllocateSystemOwned,bump,plan,prefixBytes,source,program,src,mint,dst,auth,amount,wire,
    receipts,pda⟩

/-- Layer 2 for one genesis deposit with the System-created page, from the proved Layer 1
theorem `deposit_layer1_38`. -/
theorem deposit_layer2_plug38 :
    ∀ (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize),
    AspisContracts.SdkConstant.poolSystemTokenDistinct →
    AspisContracts.SdkInstructionBuilders.systemMetas33 →
    Antecedent38 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top →
    CpiFrames26 root → SystemBodies26 system root →
    ∀ (t : ObservedTransaction13) (rss : List (List Receipt1)), system ≠ token →
    AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1 → t.1.committed = true →
    t.1.instructions = t.2.map Prod.fst → t.2.map Prod.fst = [root] →
    Thread21 t.1.instructions t.1.entry t.1.tentative →
    rss = t.2.map (fun r => scopedReceipts16 token [] r.1) → PoolCalls11 pool root = 1 →
    PhysicalTransaction pool token (a 6).key t rss ∧
    SolvencyConclusion4 pool token (a 6).key [rss] t.1.before t.1.after := by
  intro pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top systemTokenRow row h
    frame rowS t rss systemDifferent preprocess committed rootEnumeration soleRoot threading receiptAssembly onlyPool
  have result := deposit_layer1_38 pool token system a data rent runtime runtimeOut cells lamports root
    entryIx depth top systemTokenRow row h frame rowS
  obtain ⟨h26,-⟩ := h
  obtain ⟨-,-,-,-,-,-,nonnative,-,-,-,-,-,-,-,-,-,-,-,-,-,allSuccess,-⟩ := h26
  exact layer2_of_local26 pool token _ system root nonnative allSuccess result.1 t rss systemDifferent
    preprocess committed rootEnumeration soleRoot threading receiptAssembly

#print axioms deposit_layer1_38
#print axioms deposit_layer2_plug38
end AspisRefine.BorrowFix38
end
