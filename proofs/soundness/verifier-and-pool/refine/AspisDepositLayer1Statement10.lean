import AspisVaultPoolScope9
import AspisStateHandlerLogs5
import contracts.CoreSliceIteratorModel_poolChunks10
import contracts.CoreOptionResultCombinators_poolDeposit10
import contracts.SdkTypeModels_poolAsRef10
import contracts.SdkAddressDerivation_poolFind10
import EntryOwnerX21
import contracts.EntryLamports
import contracts.EntryData
import contracts.S2TrustedSdkBorrow_poolAccountInfoClone
import contracts.RuntimeCpi_S2TrustedSdkBorrow_copyTwoDataAt
import contracts.SPL_LEGACY_EXEC21_amountEffectAt
import contracts.RuntimeStackHeight_stackHeightAt
import contracts.SdkTypeModels_poolPubkeyEq
import contracts.SdkTypeModels_poolPubkeyBytes
import contracts.SdkInstructionBuilders_poolAccountMeta
import contracts.CoreArraySliceOps_poolSliceArrayEq
import contracts.CoreArraySliceOps_poolSliceArrayNe
import contracts.CoreOptionResultCombinators_poolIsOkAnd
import contracts.CoreOptionResultCombinators_poolResultOk

/-! Round 10: a statement, not a Layer 1 proof. One ExistingSamePage
execution only. All occurrence indices below are local to this execution.
The source-observation premises are deliberately visible, not a new axiom.
The record distinguishes their outstanding satisfiability from the proved
contract-interface satisfier. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix10
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix9
open AspisRefine.Pool.Combined30 AspisRefine.State.Log5
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Supplied entry and settlement slices: no manufactured SDK handles. -/
def EntrySlice10 (a : Fin 8 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7] (by scalar_tac)
def SettlementSlice10 (a : Fin 8 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 4,a 3,a 6,a 5,a 7] (by scalar_tac)
def TokenSlice10 (a : Fin 8 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 3,a 4,a 5,a 6,a 7] (by scalar_tac)

def EmptySeeds10 : Slice (Slice (Slice U8)) := Slice.from [] (by scalar_tac)

/-- Explicit TransferChecked bytes/metas shared through the argument-only
SDK rows. The amount and decimals are operands, not an assumed amount effect. -/
def TransferChecked10 (token source mint vault authority : solana_pubkey.Pubkey)
    (amount : U64) (decimals : U8) : Result solana_instruction.Instruction := do
  let bytes ← lift (core.num.U64.to_le_bytes amount)
  let data := Slice.from (12#u8 :: (bytes.val ++ [decimals])) (by
    have width := bytes.length_eq
    simp only [List.length_cons,List.length_append,List.length_nil] at *
    scalar_tac)
  .ok { program_id := token
        accounts := ⟨Array.to_slice (Array.make 4#usize
          [⟨source,false,true⟩,⟨mint,false,false⟩,⟨vault,false,true⟩,⟨authority,true,false⟩])⟩
        data := ⟨data⟩ }

/-- A single write occurrence, the successful branch of AccountWriteBoundary.
No universal alternate-before state. Bounds are checked by the caller. -/
def WriteAt10 (a : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (before after : PhysicalAccountState) : Prop :=
  start.val ≤ stop.val → stop.val - start.val = bytes.val.length →
  stop.val ≤ (before a.key).copied_data.deref.val.length →
  account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ()) →
  (after a.key).copied_owner = (before a.key).copied_owner ∧
  (after a.key).copied_lamports = (before a.key).copied_lamports ∧
  (after a.key).copied_data.deref.val =
    (before a.key).copied_data.deref.val.take start.val ++ bytes.val ++
      (before a.key).copied_data.deref.val.drop stop.val ∧
  ∀ key, key ≠ a.key → after key = before key

/-- Successful S2 metadata observations, scoped to this supplied entry slice.
No success is asserted by this row. -/
def ReadMetadata10 (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (accounts : Slice solana_account_info.AccountInfo) : Prop :=
  ∀ i a, Slice.index_usize accounts i = .ok a →
    (∀ n, solana_account_info.AccountInfo.data_len a = .ok n → n.val = (cells a.data).val.length) ∧
    (∀ b, solana_account_info.AccountInfo.data_is_empty a = .ok b →
      b = decide ((cells a.data).val = [])) ∧
    (∀ n, solana_account_info.AccountInfo.impl.lamports a = .ok n → n = lamports a.lamports)

/-- Fixed, argument-determined contracts already installed by previous lanes.
These are hypotheses, not discharged by compiling this proposition. -/
def Fixed10 : Prop :=
  AspisContracts.SdkTypeModels.poolPubkeyEq ∧
  AspisContracts.SdkTypeModels.poolPubkeyBytes ∧
  AspisContracts.SdkInstructionBuilders.poolAccountMeta ∧
  AspisContracts.CoreArraySliceOps.poolSliceArrayEq ∧
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe ∧
  AspisContracts.CoreOptionResultCombinators.poolIsOkAnd ∧
  AspisContracts.CoreOptionResultCombinators.poolResultOk ∧
  AspisContracts.CoreOptionResultCombinators.poolDeposit10 ∧
  AspisContracts.SdkTypeModels.poolAsRef10 ∧
  AspisContracts.SdkAddressDerivation.poolFind10 ∧
  AspisContracts.CoreSliceIteratorModel.poolChunks10

/-- Pure branch guard on this entry image, not a borrow through another
execution. Offset 88 is the lane's next_leaf_index; root-history capacity=256.
The successful load/selection observations below also validate the encoding. -/
def SamePageEntry10 (before : PhysicalAccountState) (lane : solana_pubkey.Pubkey)
    (n : Nat) : Prop :=
  (before lane).copied_data.deref.val.length = 768 ∧
  littleEndian1 (((before lane).copied_data.deref.val.drop 88).take 8) = n ∧
  0 < n ∧ n + 1 < 2^64 ∧ n / 256 = (n+1) / 256

/-- Physical event order and endpoints at the one execution. This is the
join's runtime/call/write provenance, not a conservation assertion. -/
def Body10 (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (b c w1 w2 w3 : PhysicalAccountState)
    (tokenBody : Execution21) : Execution21 :=
  .seq (.call ix infos signers b c true tokenBody)
    (.seq (.atom c w1) (.seq (.atom w1 w2) (.atom w2 w3)))

/-- Exactly the successful root clauses in PhysicalTransaction. Transaction
preprocessing, root enumeration, transaction threading and effective receipt
assembly are intentionally not conclusions of a handler-local statement. -/
def LocalPhysical10 (pool token key : solana_pubkey.Pubkey) (root : Execution21) : Prop :=
  root.RootSuccess ∧ Endpoints4 pool token [] root ∧
  Frames4 pool token key [] root ∧ Nested4 pool token [] root ∧
  TokenEffects4 pool token key [] root ∧ Scope4 pool token key [] root

theorem plan_deposit_spl_rent_indep (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.DepositInputsV1)
    (start count : Usize) (r1 r2 : solana_rent.Rent) :
    pair_forest.plan_deposit_transfer_v1 program accounts inputs start count false r1 =
    pair_forest.plan_deposit_transfer_v1 program accounts inputs start count false r2 := by
  simp only [pair_forest.plan_deposit_transfer_v1, Bool.false_eq_true, ite_false]

/-- Actual successful source snapshots, uniquely determined by the arguments.
This predicate occurs only as a GUARD in the once-only runtime/SDK rows below;
none of these source successes is a hypothesis of DepositLayer1Statement10. -/
def SourceSites10 (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (inputs : pair_forest.DepositInputsV1)
    (header : history.RootPageHeaderV1) (plan : vault.LegacyDepositTransferPlanV1)
    (append : history.RootPageAppendOneV1) : Prop :=
  pair_forest.load_deposit_inputs_v1 pool (EntrySlice10 a) data = .ok (.Ok inputs) ∧
  pair_forest.select_deposit_page_mode_v1 pool (EntrySlice10 a) (a 1) (a 2)
    inputs.lane inputs.append.root_sequence false = .ok (.Ok (.ExistingSamePage header,3#usize,8#usize)) ∧
  (∃ rent, pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs 3#usize 8#usize false rent = .ok (.Ok (.Spl plan))) ∧
  history.root_page_append_one_v1 header inputs.append.root = .ok append

/-- The join section 4(c,d) source-event/physical-endpoint identification,
RuntimeCpi + S2 readback, SPL-LEGACY-EXEC21, and the THREE write occurrences.
Only candidates which are this execution's successful source snapshots enter
the implication. There is ONE Pool invocation and ONE Token boundary, never
an external at two Aspis executions. The values are supplied by execution;
the row does not assert that any source call succeeds. -/
def AtSuccessfulSites10 (pool token : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (data : Slice U8)
    (root : Execution21) : Prop :=
  ∀ inputs header plan append, SourceSites10 pool a data inputs header plan append →
  ∃ (b c w1 w2 w3 : PhysicalAccountState) (tokenBody : Execution21)
      (signers : List solana_pubkey.Pubkey) (entryIx : solana_instruction.Instruction),
    entryIx.program_id = pool ∧
    root = .call entryIx (EntrySlice10 a) [] b w3 true
      (Body10 plan.instruction (SettlementSlice10 a) signers b c w1 w2 w3 tokenBody) ∧
    (let child := Execution21.call plan.instruction (SettlementSlice10 a) signers b c true tokenBody
     let execute : Nat → SignedCopyTwoSemantics := fun _ ix infos _ first second =>
       account_write.invoke_copy_two_v1 ix infos first second
     AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt execute [child] 0
       plan.instruction (SettlementSlice10 a) EmptySeeds10 0#usize 2#usize child ∧
     AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token [child] 0
       plan.instruction (SettlementSlice10 a) child) ∧
    WriteAt10 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) c w1 ∧
    WriteAt10 (a 2) append.root_start append.root_end (Array.to_slice append.root_bytes) w1 w2 ∧
    WriteAt10 (a 2) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) w2 w3

/-- Layer 1 target for ONE ExistingSamePage deposit. This is a proposition,
NOT a theorem. Its conclusion is precisely the six execution-local root
clauses of PhysicalTransaction; no transaction-assembly clause is smuggled in.
The returned witness exposes every source-determined value used by Layer 2:
the complete Instruction (ordered metas/bytes), exact ordered infos and seeds,
and their source helper terms, rather than an abstract amount-only receipt. -/
def DepositLayer1Statement10 : Prop :=
  ∀ (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat),
  Fixed10 →
  entryIx.data.slice = data →
  pool ≠ token → Function.Injective (fun i => (a i).key) →
  (a 1).owner = pool → (a 2).owner = pool →
  SamePageEntry10 root.pre (a 1).key n →
  NonNative3 token (root.pre (a 6).key) →
  AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
  AspisContracts.EntryData cells (EntrySlice10 a) root →
  AspisContracts.EntryLamports lamports (EntrySlice10 a) root →
  AspisContracts.EntryOwner (EntrySlice10 a) root →
  AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
  ReadMetadata10 cells lamports (EntrySlice10 a) →
  AtSuccessfulSites10 pool token a data root →
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token →
  AspisRefine.BorrowFix3.ReachedInvocation [root] 0 entryIx (EntrySlice10 a) root →
  AspisContracts.RuntimeStackHeight.stackHeightAt
    (fun _ => processor.runtime_stack_height_v1) [root] 0 entryIx (EntrySlice10 a) root depth →
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top →
  depth = top → top = 1#usize →
  AllCallsSucceeded root →
  pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool (EntrySlice10 a) data rent runtime =
    .ok (.Ok (),runtimeOut) →
  LocalPhysical10 pool token (a 6).key root ∧ depth = 1#usize ∧
  ∃ (inputs : pair_forest.DepositInputsV1) (header : history.RootPageHeaderV1)
      (plan : vault.LegacyDepositTransferPlanV1) (append : history.RootPageAppendOneV1),
    SourceSites10 pool a data inputs header plan append ∧
    plan.instruction.program_id = token ∧
    plan.source = (a 4).key ∧ plan.mint = (a 3).key ∧
    plan.vault = (a 6).key ∧ plan.authority = (a 5).key ∧
    (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = inputs.amount.val * unit.val) ∧
    TransferChecked10 token (a 4).key (a 3).key (a 6).key (a 5).key
      plan.amount plan.decimals = .ok plan.instruction ∧
    scopedReceipts16 token [] root = [(plan.instruction,[pool])] ∧
    ∃ bump, vault.pool_v1_vault_token_account_address pool (a 0).key = .ok ((a 6).key,bump)

/-- Reuse round 9 only at its precise, guarded scope. This is not a new
Layer 1 result and does not inspect Token implementation subtrees. -/
theorem guarded_scope10 (pool token key : solana_pubkey.Pubkey)
    (t : AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
    (rss : List (List Receipt1))
    (physical : PhysicalTransaction pool token key t rss) (committed : t.1.committed = true) :
    ∀ e ∈ t.1.instructions, GuardedPoolScopesTop9 pool token [] e :=
  committed_guarded_top9 pool token key t rss physical committed

#print DepositLayer1Statement10
#print axioms DepositLayer1Statement10
#print axioms guarded_scope10
end AspisRefine.BorrowFix10
end
